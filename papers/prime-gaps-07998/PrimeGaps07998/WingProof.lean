import PrimeGaps07998.OuterWindow
import PrimeGaps07998.PhysicalInsertion
import PrimeGaps07998.ResidualProof

/-! After the physical transform the two inputs are completely
arithmetical. In particular the outer input no longer depends on any test. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Filter Complex PositiveSide Wings

theorem outer_of_boxes (hc : GammaControl) (hs : GammaSeries) (hB : PrimeBoxes) :
    OuterBound := by
  intro w hw a t ha ht ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [main_lower hw ha he',outer_prime hB hw ha ht he',
    uniform_errors hw ha (show 0 < (1:ℕ) by decide) hc hs,
    logM_atTop.eventually (eventually_ge_atTop (2 * L1 (freq w) / (ε/3)))]
    with x hm hp hu hl hmiss
  have h := (div_le_iff₀ he').mp hl
  have hv := re_le_norm (physical (window w a x) - weilRHS (window w a x))
  rw [norm_sub_rev] at hv
  have hr := hv.trans hu.1
  rw [sub_re,physical,sub_re] at hr
  apply le_trans _ (re_le_norm _)
  have hq := hp hmiss
  unfold TestData.denom
  unfold Wings.B at hq
  linarith only [h,hm,hq,hr]

theorem physical_reduction (hr : RealWeil) (hc : GammaControl) (hs : GammaSeries)
    (hi : PhysicalInsertion) (hB : PrimeBoxes) : GapTheorem :=
  smooth_reduction hr (real_insertion hc hs hi) (residual_of_gamma hc) (outer_of_boxes hc hs hB)

end PrimeGaps
