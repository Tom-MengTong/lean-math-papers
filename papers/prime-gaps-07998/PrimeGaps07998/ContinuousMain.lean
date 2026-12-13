import PrimeGaps07998.ThinTest

/-! The continuous term in partial summation is the positive pole,
with the same dilation and no additional endpoint contribution. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Complex MeasureTheory Filter PositiveSide Wings

theorem start_cont (a x : ℝ) : Continuous (start a x) := by unfold start; fun_prop

theorem start_deriv (a x u : ℝ) : HasDerivAt (start a x) (start a x u / bandwidth a x) u := by
  have hh := (((hasDerivAt_id' u).add_const 1).div_const (bandwidth a x)).exp.const_mul x
  convert hh using 1
  · rfl
  · unfold start; ring

theorem start_int (a x : ℝ) : IntegrableOn (start a x) strip :=
  (start_cont a x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem thin_cont {w : ℝ → ℝ} (hw : RegularTest w) (T : ℝ) : Continuous (thin w T) :=
  continuous_iff_continuousAt.mpr fun v => (thin_deriv hw T v).continuousAt

theorem thin_times_start (w : ℝ → ℝ) (a x u : ℝ) :
    thin w (bandwidth a x) u * (start a x u / bandwidth a x) =
      (x / bandwidth a x) * (w u * Real.exp ((u+1)/bandwidth a x/2)) := by
  let v := (u+1)/bandwidth a x
  have h : Real.exp (-(v/2)) * Real.exp v = Real.exp (v/2) := by
    rw [← Real.exp_add,show -(v/2)+v = v/2 by ring]
  unfold thin start
  change w u * Real.exp (-(v/2)) * (x*Real.exp v / bandwidth a x) =
    (x / bandwidth a x) * (w u * Real.exp (v/2))
  rw [← h]
  ring

theorem start_parts {w : ℝ → ℝ} (hw : RegularTest w) (a x : ℝ) :
    (∫ u in strip, slope w (bandwidth a x) u * start a x u) =
      -(x / bandwidth a x * localMass w (bandwidth a x)) := by
  let T := bandwidth a x
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-6:ℝ)) (b := 6) (thin_cont hw T).continuousOn (start_cont a x).continuousOn
    (fun u _ => thin_deriv hw T u) (fun u _ => start_deriv a x u)
    ((slope_cont hw T).intervalIntegrable _ _)
    (((start_cont a x).div_const T).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num),
    thin_zero hw T (by norm_num),thin_zero hw T (by norm_num),zero_mul,zero_mul,sub_zero,zero_sub] at h
  unfold T at h
  simp_rw [thin_times_start] at h
  rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · unfold strip localMass
    linarith only [h]
  · intro u hu
    have hh : 6 ≤ |u| := by
      by_contra! hz
      exact hu ⟨(abs_lt.mp hz).1,(abs_lt.mp hz).2.le⟩
    rw [hw.vanishes _ hh,zero_mul]

theorem main_integral {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hl : 0 < logM x) :
    (∫ u in strip, slope w (bandwidth a x) u * start a x u) =
      -(Real.sqrt x * (mainTerm (window w a x)).re) := by
  have he : x / bandwidth a x = Real.sqrt x * (a*logM x) := by
    have hs := Real.sqrt_pos.mpr hx
    rw [bandwidth,div_div_eq_mul_div,div_eq_iff hs.ne']
    nlinarith only [congrArg (fun r => r * (a*logM x)) (Real.sq_sqrt hx.le)]
  rw [start_parts hw,he,window_main w ha hx hl,mul_assoc]

theorem window_real (w : ℝ → ℝ) (a x : ℝ) :
    mainTerm (window w a x) = ((mainTerm (window w a x)).re : ℂ) := by
  have h : mainTerm (window w a x) = ↑(∫ u : ℝ,
      w (bandwidth a x * (u + -Real.log (center a x))) * Real.exp (u/2)) := by
    rw [← integral_complex_ofReal]
    simp only [mainTerm,window,translate,dilate,freq,ofReal_mul]
  rw [h,ofReal_re]

end PrimeGaps.Sharp
