import PrimeGaps07998.WindowSupport

/-! Exact Jacobian at the shifted centre, followed by a limit for a
fixed smooth test on [-6,6]. No sign restriction is put on its values. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Filter MeasureTheory Complex PositiveSide
open scoped Topology

theorem bandwidth_grows {a : ℝ} (ha : 0 < a) : Tendsto (bandwidth a) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [bandwidth_dominates ha (show 0 < |b| + 1 by positivity)] with x hx
  refine le_trans ?_ hx
  have h : b ≤ |b|+1 := le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
  exact h.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

def localMass (w : ℝ → ℝ) (T : ℝ) :=
  ∫ v, w v * Real.exp ((v+1)/T/2)

theorem window_main (w : ℝ → ℝ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hl : 0 < logM x) :
    (mainTerm (window w a x)).re = (a * logM x) * localMass w (bandwidth a x) := by
  let T := bandwidth a x
  let q := Real.log (center a x)
  let f := fun v : ℝ => w v * Real.exp ((v+1)/T/2)
  have ht : 0 < T := bandwidth_pos ha hx hl
  have he : mainTerm (window w a x) =
      ↑(∫ u : ℝ, Real.sqrt x * f (T * (u + -q))) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change ↑(w (T * (u + -q))) * (Real.exp (u/2):ℂ) = _
    have hh : Real.exp (u/2) =
        Real.sqrt x * Real.exp ((T*(u + -q) + 1)/T/2) := by
      have hl' : Real.exp (logM x) = Real.sqrt x := Real.exp_log (Real.sqrt_pos.mpr hx)
      have hq : q = 2 * logM x + 1/T := center_log hx
      rw [← hl',← Real.exp_add,hq]
      congr 1
      field_simp
      ring
    simp only [f,hh,ofReal_mul]
    ring
  have he' : (∫ u : ℝ, f (T*(u + -q))) = T⁻¹ * localMass w T := by
    rw [integral_add_right_eq_self (fun t => f (T*t)),Measure.integral_comp_mul_left f T,
      abs_of_pos (inv_pos.mpr ht),smul_eq_mul]
    rfl
  rw [he,ofReal_re,integral_const_mul,he',← mul_assoc]
  have hT : Real.sqrt x * T⁻¹ = a * logM x := by
    unfold T bandwidth
    have hs := Real.sqrt_pos.mpr hx
    field_simp
  rw [hT]

theorem localMass_limit {w : ℝ → ℝ} (hw : RegularTest w) :
    Tendsto (localMass w) atTop (𝓝 (data w).value) := by
  have hi : Integrable w := hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun T v : ℝ => w v * Real.exp ((v+1)/T/2)) (f := w)
    (fun v => ‖w v‖ * Real.exp 4) ?_ ?_ (hi.norm.mul_const _) ?_
  · filter_upwards with T
    exact (hw.smooth.continuous.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    filter_upwards with v
    by_cases hv : 6 ≤ |v|
    · simp [hw.vanishes v hv]
    rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (zero_lt_one.trans_le hT)]
    linarith [le_abs_self v]
  · filter_upwards with v
    have hh := (tendsto_const_nhds (x := v+1) (f := (atTop : Filter ℝ))).div_atTop
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
    simpa using (tendsto_const_nhds (x := w v)).mul (Real.continuous_exp.continuousAt.tendsto.comp
      (hh.div_const 2))

theorem main_lower {w : ℝ → ℝ} (hw : RegularTest w) {a : ℝ} (ha : 0 < a)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, logM x * (a * (data w).value - ε) ≤ (mainTerm (window w a x)).re := by
  have h := ((localMass_limit hw).comp (bandwidth_grows ha)).const_mul a
  filter_upwards [eventually_gt_atTop 0,logM_atTop.eventually (eventually_gt_atTop 0),
    h.eventually (lt_mem_nhds (show a*(data w).value - ε < a*(data w).value by linarith))]
    with x hx hl hx'
  rw [window_main w ha hx hl,mul_comm a (logM x), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt hx') hl.le

end PrimeGaps
