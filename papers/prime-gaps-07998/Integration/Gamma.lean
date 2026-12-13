import PrimeGaps07998.Vertical
import Zeta23.Analytic.Stirling
import Zeta23.GammaFacts.StirlingVert

/-! Specialize the vertical digamma estimate to 1/4 + iu. -/
noncomputable section
namespace PrimeGaps
open Complex

theorem gamma_continuous : Continuous gammaWeight := by
  have hd : Continuous (fun t : ℝ => digamma (1/4 + I*t/2)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz : 1/4 + I*(t:ℂ)/2 ∈ Complex.integerComplement := by
      rintro ⟨j,hj⟩
      have he := congrArg Complex.re hj
      norm_num at he
      have h0 : (0:ℤ) < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
      have h1 : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
      omega
    exact (Zeta23.Stirling.differentiableAt_digamma hz).continuousAt.comp (f := fun u : ℝ => (1:ℂ)/4+I*u/2)
      (show ContinuousAt (fun u : ℝ => (1:ℂ)/4+I*u/2) t by fun_prop)
  exact (Complex.continuous_re.comp hd).sub continuous_const

theorem gammaControl : GammaControl := by
  apply gamma_control gamma_continuous
  intro t ht
  exact Zeta23.StirlingVert.re_digamma_stirling' (by norm_num : (0:ℝ) < 1/4) (by norm_num) ht

#print axioms gammaControl
end PrimeGaps
