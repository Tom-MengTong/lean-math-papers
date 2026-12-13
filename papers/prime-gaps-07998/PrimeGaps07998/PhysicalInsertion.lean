import PrimeGaps07998.WindowSupport
import PrimeGaps07998.AnalyticInputs

/-! Subtract the pair sum on the physical side before estimating it.
The cancellation of its unit × unit occurrence is exact. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Filter PositiveSide

def PhysicalInsertion : Prop :=
  ∀ w : ℝ → ℝ, RegularTest w →
  ∀ a : ℝ, 0 < a → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in atTop,
      ‖physical (window w a x) - double (outerN x) (outerColumn J x) (window w a x)‖ ≤
        logM x * ε

def signedBudget (w : ℝ → ℝ) (J : ℕ) := 2 * L1 (freq w) * (1+columnBound J)

theorem uniform_errors {w : ℝ → ℝ} (hw : RegularTest w) {a : ℝ} (ha : 0 < a)
    {J : ℕ} (hj : 0 < J) (hc : GammaControl) (hs : GammaSeries) :
    ∀ᶠ x : ℝ in atTop,
      ‖weilRHS (window w a x) - physical (window w a x)‖ ≤ 2 * L1 (freq w) ∧
      ‖shiftedRHS (outerN x) (outerColumn J x) 1 (window w a x) -
        double (outerN x) (outerColumn J x) (window w a x)‖ ≤ 2 * L1 (freq w) * columnBound J := by
  filter_upwards [window_above hw ha,outer_fit ha,
    logM_atTop.eventually (eventually_ge_atTop 100)] with x hf ht hl
  obtain ⟨hk,hr,hr'⟩ := hf
  have hT := zero_lt_one.trans_le ht.1
  have ha0 := L1_nonneg (freq w)
  constructor
  · rw [formula hk le_rfl hr hc hs,physical,sub_right_comm,sub_self,zero_sub,norm_neg]
    refine (coarse_tail hk hr).trans ?_
    rw [mass_window _ hT,mul_comm]
    exact mul_le_mul_of_nonneg_left (div_le_self ha0 ht.1) (by norm_num)
  · apply (physical_error hk hr' hc hs (outerColumn J x)).trans
    rw [mass_window _ hT]
    have hN := mul_le_mul_of_nonneg_right ht.2 (harm_positive (outerN x) (outerColumn J x))
    have he := hN.trans (mul_le_mul_of_nonneg_left (total_harm hl hj) hT.le)
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L1 (freq w) /
      bandwidth a x * 2)).trans_eq ?_
    field_simp

theorem real_insertion (hc : GammaControl) (hs : GammaSeries) (hi : PhysicalInsertion) :
    Insertion := by
  intro w hw a ha J hj ε he
  have he' := half_pos he
  filter_upwards [uniform_errors hw ha hj hc hs,hi w hw a ha J hj (ε/2) he',
    logM_atTop.eventually (eventually_ge_atTop (signedBudget w J / (ε/2)))]
    with x hu hi' hl
  have h := (div_le_iff₀ he').mp hl
  unfold signedBudget at h
  let W := window w a x
  let P := physical W
  let D := double (outerN x) (outerColumn J x) W
  let S := shiftedRHS (outerN x) (outerColumn J x) 1 W
  have h1 := dist_triangle (weilRHS W) P S
  have h2 := dist_triangle P D S
  rw [dist_comm D S] at h2
  simp only [dist_eq_norm] at h1 h2
  change ‖weilRHS W - P‖ ≤ _ ∧ ‖S - D‖ ≤ _ at hu
  change ‖P - D‖ ≤ _ at hi'
  change ‖weilRHS W - S‖ ≤ _
  linarith only [h1,h2,hu.1,hu.2,hi',h]

end PrimeGaps
