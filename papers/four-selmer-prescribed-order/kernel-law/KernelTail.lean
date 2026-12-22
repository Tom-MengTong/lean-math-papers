import KernelIncidence

open Finset Module Matrix
noncomputable section
namespace FourSelmer.Flip
variable {r : ℕ}

lemma count_test {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    Nat.card {x // p x} = ∑ x : X, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
  simp

lemma cross_count {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → Prop) :
    ∑ x : X, Nat.card {y // p x y} = ∑ y : Y, Nat.card {x // p x y} := by
  classical
  simp_rw [count_test]
  exact sum_comm

lemma kills_total {X : Type} [Fintype X] (v : X → Vec r) (hv : ∀ x, v x ≠ 0) :
    (∑ x : X, Nat.card (kills (v x))) * 2^r ≤ Nat.card X * (Nat.card (Al r)*2) := by
  rw [sum_mul, Nat.card_eq_fintype_card, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => kills_bound (hv x)

lemma union_bound {X A : Type} [Fintype X] [Finite A] (p : X → A → Prop) :
    Nat.card {a // ∃ x, p x a} ≤ ∑ x, Nat.card {a // p x a} := by
  classical
  let _ := Fintype.ofFinite A
  rw [cross_count p, count_test]
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i h
    exact Nat.card_pos_iff.mpr ⟨⟨⟨h.choose, h.choose_spec⟩⟩, inferInstance⟩
  · exact Nat.zero_le _

theorem intersection {X : Type} [Fintype X] (v : X → Vec r) (hv : ∀ x, v x ≠ 0) :
    Nat.card {A : Al r // ∃ x, A.val *ᵥ v x = 0} * 2^r ≤
      Nat.card X * (Nat.card (Al r)*2) :=
  (Nat.mul_le_mul_right _ (union_bound (fun x (A : Al r) => A.val *ᵥ v x = 0))).trans
    (kills_total v hv)

lemma vector_mass (r : ℕ) :
    (∑ x : Vec r, Nat.card (kills x)) ≤ 3 * Nat.card (Al r) := by
  have hk (x : Vec r) : Nat.card (kills x) * 2^r ≤ Nat.card (Al r)*2 +
      (if x = 0 then Nat.card (Al r)*2^r else 0) := by
    by_cases h : x = 0
    · subst x
      rw [ite_eq_left rfl]
      exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
        (Subtype.val : kills (0 : Vec r) → Al r) Subtype.val_injective)).trans
        (Nat.le_add_left _ _)
    · exact (kills_bound h).trans (Nat.le_add_right _ _)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^r)
  rw [sum_mul]
  apply (sum_le_sum (s := univ) fun x _ => hk x).trans
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, sum_ite_eq', ite_eq_left (mem_univ _)]
  apply le_of_eq; ring

theorem large_nullity (r k : ℕ) :
    Nat.card {A : Al r // k ≤ nul A.val} * 2^k ≤ 3 * Nat.card (Al r) := by
  classical
  let _ := Fintype.ofFinite (Al r)
  apply le_trans _ (vector_mass r)
  unfold kills
  rw [← cross_count (fun (A : Al r) x => A.val *ᵥ x = 0), count_test, sum_mul]
  refine sum_le_sum fun A _ => ?_
  split
  · rename_i h
    rw [one_mul]
    change 2^k ≤ Nat.card (LinearMap.ker A.val.mulVecLin)
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide) h
  · simp

#print axioms intersection
#print axioms large_nullity
theorem bad_block {Y : Type} [AddCommGroup Y] [Module F Y] (Q : Vec r →ₗ[F] Y) :
    Nat.card {A : Al r // ∃ x : Vec r, x ≠ 0 ∧ Q x = 0 ∧ A.val *ᵥ x = 0} *
      2 ^ finrank F (LinearMap.range Q) ≤ Nat.card (Al r) * 2 := by
  classical
  let X := {x : LinearMap.ker Q // x ≠ 0}
  let _ := Fintype.ofFinite X
  have h := intersection (r := r) (fun x : X => x.val.val)
    (fun x h => x.property (Subtype.ext h))
  have hX : Nat.card X ≤ 2^finrank F (LinearMap.ker Q) := by
    have c := Nat.card_le_card_of_injective (Subtype.val : X → LinearMap.ker Q)
      Subtype.val_injective
    rwa [Module.natCard_eq_pow_finrank (K := F) (V := ↥(LinearMap.ker Q)), Nat.card_zmod] at c
  have hd := Q.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  have ev (A : Al r) : (∃ x : Vec r, x ≠ 0 ∧ Q x = 0 ∧ A.val *ᵥ x = 0) ↔
      ∃ x : X, A.val *ᵥ x.val.val = 0 := by
    constructor
    · rintro ⟨x, hx, hq, ha⟩
      exact ⟨⟨⟨x,hq⟩,fun he => hx (congrArg Subtype.val he)⟩,ha⟩
    · rintro ⟨x,ha⟩
      exact ⟨x.val.val,fun he => x.property (Subtype.ext he), x.val.property, ha⟩
  simp_rw [ev]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ finrank F (LinearMap.ker Q))
  rw [mul_assoc, ← pow_add, hd, mul_comm (Nat.card (Al r) * 2)]
  exact h.trans (Nat.mul_le_mul_right _ hX)

#print axioms bad_block
end FourSelmer.Flip
