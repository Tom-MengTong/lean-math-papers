import RawProject
import KernelTail

noncomputable section
open LinearMap Module FourSelmer.Flip FourSelmer.Reduction
namespace FourSelmer.Raw
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]
    (U : forms F X) (R : Y →ₗ[F] Dual F X)
    (good : ∀ x, U.val x = 0 → R.flip x = 0 → x = 0)

include good in
theorem direct_law [Finite (forms F Y)] {r : ℕ} (b : Basis (Fin r) F (K U R)) (j : ℕ) :
    (Nat.card {V : forms F Y // Nat.card (full U R V) = 2^j} : ℚ) /
      Nat.card (forms F Y) = law r j := by
  obtain ⟨T,ht⟩ := lift U R
  have e (V : forms F Y) : Nat.card (full U R V) = 2^j ↔
      finrank F (reduced U R V T) = j := by
    rw [Nat.card_congr (Equiv.ofBijective _ (raw_bijective U R V T ht good))]
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod,
      pow_right_inj₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1)]
  simp_rw [e]
  exact ((cut_uniform (residual U R).flip) (shift U T)
    (fun W => finrank F (ker W.val) = j)).symm.trans (form_law b j)

omit [FiniteDimensional F X] in
include good in
lemma dim_exact : finrank F (K U R) + finrank F (ker U.val) = finrank F Y := by
  have hi : Function.Injective (residual U R) := by
    intro x z e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply good
    · rw [map_sub, show U.val x.val = 0 from x.property, show U.val z.val = 0 from z.property,
        sub_self]
    · rw [map_sub]; exact sub_eq_zero.mpr e
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (range (residual U R))
  rw [dualCoannihilator_range_eq_ker_flip, finrank_range_of_inj hi, add_comm] at h
  exact h

#print axioms direct_law
#print axioms dim_exact
end FourSelmer.Raw
