import FormLaw
import Transition
import Mathlib.FieldTheory.Finiteness

/-! Exact conditional size law for the radical, after the hypotheses of
the block argument hold. -/
noncomputable section
open LinearMap Module FourSelmer.Flip
namespace FourSelmer.Reduction
variable {X Y H : Type}
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup H] [Module F H]
variable (N : X ≃ₗ[F] Dual F X) (Q : Y →ₗ[F] H) (R : Y →ₗ[F] Dual F X)
  (ha : ∀ x, N x x = 0) (hq : Function.Surjective Q)

include hq in
lemma size_eq [FiniteDimensional F Y] (V : forms F Y) :
    Nat.card (solutions N Q R V.val) = 2 ^ finrank F (ker (cut Q (V.val + correction N R))) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (radical_bijective N Q R V.val hq)),
      Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

include ha hq in
theorem mixed_kernel [FiniteDimensional F Y] [Finite (forms F Y)] {r : ℕ}
    (b : Basis (Fin r) F (ker Q)) (j : ℕ) :
    (Nat.card {V : forms F Y // Nat.card (solutions N Q R V.val) = 2^j} : ℚ) /
       Nat.card (forms F Y) = law r j := by
  let T : forms F Y := ⟨correction N R, correction_alt N R ha⟩
  have e : ∀ V : forms F Y, Nat.card (solutions N Q R V.val) = 2^j ↔
      finrank F (ker (restrictForm Q (V+T)).val) = j := by
    intro V
    rw [size_eq N Q R hq, pow_right_inj₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1)]
    rfl
  simp_rw [e]
  exact ((cut_uniform Q) T (fun W => finrank F (ker W.val) = j)).symm.trans (form_law b j)

#print axioms mixed_kernel
end FourSelmer.Reduction
