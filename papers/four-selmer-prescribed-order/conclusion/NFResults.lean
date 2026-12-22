import NFAttain
import PGWeighted
import PGMatrix
import ZZGeneral

/-! A common exponent for the two populations. The natural theorem and the
diagonal comparison use precisely the external distributions in NDExternal.
The matrix replacement and the sparse laws have no such inputs. -/
open Filter Topology FourSelmer.Twist FourSelmer.Pick
noncomputable section
namespace FourSelmer.Smith

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- Use Range.general under (L). The four unconditional sparse
specializations use Range.gap_two, Range.fixed_gap, Range.centers,
and Range.powers. Each contains the full rectangles and both fibres. -/
theorem results (h : Good W) (a : First W) (b : SecondEstimate W) :
    ∃ c, Conclusion W c ∧
      (∀ R ε, 0 ≤ R → 0 < ε → ∃ L, Range W c R ε L) ∧
      ∀ (r : ℕ) (κ : ℝ), (r=3 ∨ r=5) → 0 < κ → κ ≤ (10:ℝ)^(-6:ℤ) →
      (∀ᶠ X : ℝ in atTop, ∀ (τ : QFinPlaces) (σ : QRealPlace),
        Realized W τ σ r κ X (high (height κ X)) (height κ X)) ∧
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (sf : ℝ → Bool),
        Tendsto (fun X => distTV W τ σ r κ X (high (height κ X)) (height κ X) (sf X))
          atTop (𝓝 1) := by
  obtain ⟨c,e⟩ := natural h ⟨a,b⟩
  refine ⟨c,e,fun R ε u v => ?_,fun r κ p q w => ?_⟩
  · obtain ⟨L,z⟩ := e.extend u v
    exact ⟨L,e,u,z⟩
  exact ⟨attainable e p q w,diagonal e p q w⟩

#print axioms results
#print axioms FourSelmer.Pick.marked_replacement
#print axioms FourSelmer.Pick.all_distributions
#print axioms FourSelmer.PrimeSample.gap_two_distributions
end FourSelmer.Smith
