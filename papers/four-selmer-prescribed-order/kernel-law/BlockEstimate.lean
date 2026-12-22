import TwoErrors
import FixedTest

open Module LinearMap FourSelmer.Flip FourSelmer.Reduction FourSelmer.Raw
noncomputable section
namespace FourSelmer.TestLaw
variable {a : ℕ} {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

/-- Section 8 for the independent alternating blocks. Test the cardinality of
the actual radical, not a variable supplied by a nullity-law hypothesis. -/
theorem block_estimate [Fintype (Al a)] [Fintype (forms F Y)]
    (R : Y →ₗ[F] Dual F (Vec a)) (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1)
    (c : ℕ) (hc : 2*c ≤ finrank F Y) :
    ‖avg (fun A : Al a => conditionalMean A R f) - model (a+finrank F Y) f‖ ≤
      4/3*(2:ℝ)⁻¹^c + 2*2*(2:ℝ)⁻¹^finrank F (range R.flip) + 2*3*(2:ℝ)⁻¹^c := by
  let _ : Nonempty (Al a) := ⟨⟨0, by constructor <;> simp [Matrix.IsSymm]⟩⟩
  have h₁ : Nat.card {A : Al a // clash A R} * 2^finrank F (range R.flip) ≤
      Fintype.card (Al a) * 2 := by
    rw [← Nat.card_eq_fintype_card (α := Al a)]
    exact bad_block R.flip
  have h₂ : Nat.card {A : Al a // c ≤ nul A.val} * 2^c ≤ Fintype.card (Al a) * 3 := by
    rw [← Nat.card_eq_fintype_card (α := Al a), mul_comm (Nat.card (Al a))]
    exact large_nullity a c
  refine two_errors (fun A => clash A R) (fun A => c ≤ nul A.val) _ c 2 3 h₁ h₂ _ _
    (fun A => avg_norm _ (fun V => hf _)) (model_norm _ _ hf) (by positivity) ?_
  intro A ha hn
  exact fixed_test A R ha c (by omega) f hf

#print axioms block_estimate
end FourSelmer.TestLaw
