module

public import CasselsMoments.Block
public import CasselsMoments.Moment

@[expose] public section

/-! Binary orthogonality and the signed remainder in the block step. -/
open Module Finset
noncomputable section
namespace CasselsMoments

abbrev F := ZMod 2

def phase (a : F) : ℚ := if a = 0 then 1 else -1

theorem phase_add (a b : F) : phase (a + b) = phase a * phase b := by
  have cases : ∀ x : F, x = 0 ∨ x = 1 := by decide
  have two : (1 : F) + 1 = 0 := by decide
  rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;> simp [two, phase]

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem phase_sum [Fintype V] (f : Module.Dual F V) (hf : f ≠ 0) :
    ∑ y, phase (f y) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => phase (f y))
  simp only [Equiv.coe_addLeft, map_add, phase_add, ← mul_sum] at e
  rw [show phase (f x) = -1 by simp [phase, hx]] at e
  linarith

/-- Orthogonality with an arbitrary row weight. -/
theorem rows {W : Type*} [AddCommGroup W] [Module F W] [Fintype W] [Fintype V]
    (f : V →ₗ[F] Module.Dual F W) [Fintype (LinearMap.ker f)] (g : V → ℚ) :
    (∑ x, (∑ y, phase (f x y)) * g x) =
      (Fintype.card W : ℚ) * ∑ x : LinearMap.ker f, g x.val := by
  classical
  let s := univ.filter (fun x => x ∈ LinearMap.ker f)
  have hs : ∀ x, x ∈ s ↔ x ∈ LinearMap.ker f := by simp [s]
  rw [← sum_subtype s hs g, mul_sum]
  symm
  calc
    _ = ∑ x ∈ s, (∑ y, phase (f x y)) * g x := by
      refine sum_congr rfl fun x hx => ?_
      have hz : f x = 0 := (hs x).mp hx
      simp [hz, phase]
    _ = _ := by
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      rw [phase_sum _ (show f x ≠ 0 from fun h => hx ((hs x).mpr h)), zero_mul]

variable (B : V →ₗ[F] Module.Dual F V) (O T : Submodule F V)

def onOld : O →ₗ[F] Module.Dual F O := O.subtype.dualMap.comp (B.domRestrict O)

theorem onOld_ker :
    LinearMap.ker (onOld B O) = (oldRad B O).comap O.subtype := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_comap]
  change (∀ y : O, B x.val y.val = 0) ↔ x.val ∈ O ⊓ O.dualAnnihilator.comap B
  simp only [Submodule.mem_inf, x.property, true_and, Submodule.mem_comap,
    Submodule.mem_dualAnnihilator, Subtype.forall]

def size (W : Type*) [AddCommGroup W] [Module F W] : ℚ := 2 ^ finrank F W

theorem size_card (W : Type*) [AddCommGroup W] [Module F W] [Fintype W] :
    size W = Fintype.card W := by
  rw [card_binary]
  simp [size, F]

theorem size_pos (W : Type*) [AddCommGroup W] [Module F W] : 0 < size W := by
  unfold size
  positivity

variable [Fintype V]
open scoped Classical

theorem old_rows (g : V → ℚ) :
    (∑ x : O, (∑ y : O, phase (B x.val y.val)) * g x.val) =
      size O * ∑ x : oldRad B O, g x.val := by
  have leO : oldRad B O ≤ O := inf_le_left
  have e := rows (onOld B O) (fun x : O => g x.val)
  rw [size_card]
  refine e.trans ?_
  congr 1
  generalize hk : LinearMap.ker (onOld B O) = U
  have hu : U = (oldRad B O).comap O.subtype := hk.symm.trans (onOld_ker B O)
  rw [hu]
  exact Fintype.sum_equiv (Submodule.comapSubtypeEquivOfLe leO).toEquiv
    (fun x => g x.val.val) (fun x => g x.val) (fun _ => rfl)

theorem radical_sum :
    (∑ x : O, ∑ y : O, phase (B x.val y.val)) = size O * size (oldRad B O) := by
  simpa only [mul_one, sum_const, card_univ, nsmul_eq_mul, size_card] using
    old_rows B O (fun _ => 1)

theorem tested_sum :
    (∑ x : O, ∑ y : O, ∑ d : T, phase (B x.val (y.val + d.val))) =
      size O * (size T * size (LinearMap.ker (cross B O T))) := by
  simp only [map_add, phase_add, ← mul_sum, ← sum_mul]
  rw [old_rows B O (fun x => ∑ d : T, phase (B x d.val))]
  congr 1
  simpa only [mul_one, sum_const, card_univ, nsmul_eq_mul, size_card] using!
    rows (cross B O T) (fun _ => 1)

/-- Terms with both nonzero old row and nonzero test vector. -/
def remainderSum : ℚ :=
  ∑ x ∈ (univ : Finset O).erase 0, ∑ d ∈ (univ : Finset T).erase 0,
    ∑ y : O, phase (B x.val (y.val + d.val))

def correction : ℚ := remainderSum B O T / (size O * size T)

theorem decompose :
    size (LinearMap.ker (cross B O T)) =
      (size T)⁻¹ * size (oldRad B O) + (1 - (size T)⁻¹) + correction B O T := by
  let g : O → T → ℚ := fun x d => ∑ y : O, phase (B x.val (y.val + d.val))
  have hzero : (∑ x, g x 0) = size O * size (oldRad B O) := by
    simpa [g] using radical_sum B O
  have hx : ∀ d : T, g 0 d = size O := by
    intro d
    simp [g, phase, size_card]
  have hz : (∑ d ∈ (univ : Finset T).erase 0, g 0 d) + size O = size T * size O := by
    have e := sum_erase_add univ (g 0) (mem_univ (0 : T))
    rw [hx 0] at e
    rw [e]
    simp [hx, size_card]
  have hall : (∑ x, ∑ d, g x d) =
      size O * (size T * size (LinearMap.ker (cross B O T))) := by
    rw [← tested_sum]
    exact sum_congr rfl fun x _ => sum_comm
  have split : (∑ x, ∑ d, g x d) =
      (remainderSum B O T + ∑ d ∈ (univ : Finset T).erase 0, g 0 d) + ∑ x, g x 0 := by
    unfold remainderSum
    rw [sum_erase_add univ (fun x : O => ∑ d ∈ (univ : Finset T).erase 0, g x d)
       (mem_univ 0), ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_erase_add univ (g x) (mem_univ 0)).symm
  rw [hall, hzero] at split
  have ho := size_pos O
  have ht := size_pos T
  unfold correction
  field_simp
  linarith only [split, hz]

/-- Unfold all n old signs in the correction. Each summand keeps the
same form B. One factor has a nonzero new test vector. -/
theorem signed_products (n : ℕ) :
    size (oldRad B O) ^ n * correction B O T =
      (∑ p : Fin n → O × O,
        ∑ x ∈ (univ : Finset O).erase 0, ∑ d ∈ (univ : Finset T).erase 0,
          ∑ y : O, (∏ i, phase (B (p i).1.val (p i).2.val)) *
                   phase (B x.val (y.val + d.val))) /
        (size O ^ n * (size O * size T)) := by
  have h : (∑ p : O × O, phase (B p.1.val p.2.val)) = size O * size (oldRad B O) := by
    rw [Fintype.sum_prod_type]
    exact radical_sum B O
  have hpow := Fintype.sum_pow (fun p : O × O => phase (B p.1.val p.2.val)) n
  rw [h, mul_pow] at hpow
  have ho := size_pos O
  have ht := size_pos T
  simp only [← mul_sum, ← sum_mul]
  rw [← hpow]
  unfold correction remainderSum
  field_simp

end CasselsMoments
