import PARefine

/-! Telescoping control of both the local densities and the large
squares. The latter uses injectivity of the affine value, rather
than counting primes in growing progressions. -/
open Finset Real
namespace FourSelmer.PrimeSample
noncomputable section

def cost (q : ℕ) : ℝ := 1 / ((q:ℝ)*(q-1:ℝ))

lemma telescope (S : Finset ℕ) {a : ℕ} (ha : 0 < a) (h : ∀ j ∈ S, a < j) :
    ∑ q ∈ S, cost q ≤ 1/(a:ℝ) := by
  suffices u : ∀ n : ℕ, ∀ T : Finset ℕ, T.card ≤ n →
      ∀ b : ℕ, 0 < b → (∀ j ∈ T, b < j) → ∑ q ∈ T, cost q ≤ 1/(b:ℝ) from
    u S.card S le_rfl a ha h
  intro n
  induction n with
  | zero =>
    intro T ct b hb _
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero ct),sum_empty]
    positivity
  | succ n ih =>
    intro T ct b hb hT
    rcases T.eq_empty_or_nonempty with e|e
    · rw [e,sum_empty]
      positivity
    let q := T.min' e
    have hq : q ∈ T := T.min'_mem e
    have he := hT q hq
    have hi : (T.erase q).card ≤ n := by
      rw [card_erase_of_mem hq]
      omega
    have hd := ih _ hi q (by omega) fun j hj =>
      lt_of_le_of_ne (T.min'_le j (mem_erase.mp hj).2) (Ne.symm (mem_erase.mp hj).1)
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hl : (b:ℝ) ≤ q-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast he
    have hq' : (0:ℝ) < q := by linarith
    have hg : (0:ℝ) < q-1 := hb'.trans_le hl
    rw [← add_sum_erase _ _ hq]
    calc
      _ ≤ cost q + 1/(q:ℝ) := add_le_add_right hd _
      _ = 1 / ((q:ℝ)-1) := by unfold cost; field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le hb' hl

variable {M : ℕ} {x A : ℝ} {a : ZMod M} {l k : ℤ} {q : ℕ}

lemma Slice.val_pos (S : Slice a x A l k) {p : ℕ} (h : p ∈ cell a x) :
    0 < affineValue l k p := by
  have e := S.pos p h
  unfold affineValue
  omega

lemma Slice.large (S : Slice a x A l k) (hx : 0 ≤ A*x) (hq : 1 < q) :
    ((loss a x l k q).card:ℝ) ≤ A*x * cost q := by
  let y := ⌊A*x⌋₊
  let m := q*q
  let f := fun p => affineValue l k p / m
  have hd (p : ℕ) (hp : p ∈ loss a x l k q) : f p * m = affineValue l k p :=
    Nat.div_mul_cancel (mem_filter.mp hp).2
  have c : (loss a x l k q).card ≤ y/m := by
    have hj : Set.InjOn f (loss a x l k q) := by
      intro p hp r hr eq
      refine affine_inj _ S.slope S.pos (mem_filter.mp hp).1 (mem_filter.mp hr).1 ?_
      exact (hd p hp).symm.trans ((congrArg (· * m) eq).trans (hd r hr))
    have E : (loss a x l k q).image f ⊆ Ioc 0 (y/m) := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      have g := (mem_filter.mp hp).1
      refine mem_Ioc.mpr ⟨Nat.pos_of_ne_zero ?_,Nat.div_le_div_right (Nat.le_floor (S.top p g))⟩
      intro z
      have e := hd p hp
      rw [z,zero_mul] at e
      exact (S.val_pos g).ne e
    simpa only [card_image_of_injOn hj,Nat.card_Ioc,Nat.sub_zero] using card_le_card E
  have g := (Nat.mul_le_mul_right m c).trans (Nat.div_mul_le_self y m)
  have hp : (1:ℝ) < q := by exact_mod_cast hq
  unfold cost
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have r : ((loss a x l k q).card:ℝ) * (q*(q:ℝ)) ≤ A*x := by
    have h := (Nat.cast_le (α:=ℝ)).mpr g
    simp only [m,Nat.cast_mul] at h
    exact h.trans (Nat.floor_le hx)
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg q))
    (Nat.cast_nonneg _)) r

#print axioms telescope
#print axioms Slice.large
end
end FourSelmer.PrimeSample
