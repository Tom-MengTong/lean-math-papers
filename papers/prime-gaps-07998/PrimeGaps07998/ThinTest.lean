import PrimeGaps07998.WindowBox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The smooth physical weight with the full square-root denominator.
Integration is in the bounded log coordinate v. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Filter MeasureTheory Set Wings
open scoped ContDiff

def strip := Ioc (-6:ℝ) 6

def thin (w : ℝ → ℝ) (T v : ℝ) := w v * Real.exp (-((v+1)/T/2))

def slope (w : ℝ → ℝ) (T v : ℝ) := (deriv w v - w v * (1/T/2)) * Real.exp (-((v+1)/T/2))

theorem thin_deriv {w : ℝ → ℝ} (hw : RegularTest w) (T v : ℝ) :
    HasDerivAt (thin w T) (slope w T v) v := by
  have h := (hw.smooth.differentiable (by simp) v).hasDerivAt
  have hg := (((((hasDerivAt_id' v).add_const 1).div_const T).div_const 2).neg).exp
  convert h.mul hg using 1
  · rfl
  · simp only [slope,Pi.neg_apply]
    ring

theorem slope_cont {w : ℝ → ℝ} (hw : RegularTest w) (T : ℝ) :
    Continuous (slope w T) := by
  have h := (contDiff_infty_iff_deriv.mp hw.smooth).2.continuous
  have h' := hw.smooth.continuous
  unfold slope
  fun_prop

theorem thin_zero {w : ℝ → ℝ} (hw : RegularTest w) (T : ℝ) {v : ℝ} (hv : 6 ≤ |v|) :
    thin w T v = 0 := by rw [thin,hw.vanishes _ hv,zero_mul]

theorem slope_int {w : ℝ → ℝ} (hw : RegularTest w) (T : ℝ) :
    IntegrableOn (slope w T) strip := (slope_cont hw T).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem slope_primitive {w : ℝ → ℝ} (hw : RegularTest w) (T : ℝ) {v : ℝ} (hv : v ≤ 6) :
    (∫ u in Ioc v 6, slope w T u) = -thin w T v := by
  rw [← intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => thin_deriv hw T u)
      ((slope_cont hw T).intervalIntegrable _ _),
    thin_zero hw T (by norm_num : (6:ℝ) ≤ |6|),zero_sub]

theorem slope_total {w : ℝ → ℝ} (hw : RegularTest w) (T : ℝ) :
    (∫ u in strip, slope w T u) = 0 := by
  rw [strip,slope_primitive hw T (by norm_num),thin_zero hw T (by norm_num),neg_zero]

theorem slope_step {w : ℝ → ℝ} (hw : RegularTest w) (T v : ℝ) :
    (∫ u in strip, (Ici v).indicator (slope w T) u) = -thin w T v := by
  rw [setIntegral_indicator measurableSet_Ici]
  by_cases h : v ≤ -6
  · rw [inter_eq_self_of_subset_left (show strip ⊆ Ici v from fun _ hu => h.trans hu.1.le),
      slope_total hw,thin_zero hw T (le_trans (by linarith) (neg_le_abs v)),neg_zero]
  by_cases h' : v ≤ 6
  · have he : strip ∩ Ici v = Icc v 6 := by
      ext x
      simp only [strip,mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
      constructor
      · rintro ⟨⟨_,hx⟩,hv⟩; exact ⟨hv,hx⟩
      · rintro ⟨hv,hx⟩; exact ⟨⟨by linarith,hx⟩,hv⟩
    rw [he,integral_Icc_eq_integral_Ioc,slope_primitive hw T h']
  · have he : strip ∩ Ici v = ∅ := by
      ext x
      simp only [strip,mem_inter_iff,mem_Ioc,mem_Ici,mem_empty_iff_false,iff_false]
      rintro ⟨⟨_,hx⟩,hv⟩
      linarith
    rw [he,setIntegral_empty,thin_zero hw T ((le_of_not_ge h').trans (le_abs_self _)),neg_zero]

def bound (w : ℝ → ℝ) (v : ℝ) := (|deriv w v| + |w v|) * Real.exp 4
def variation (w : ℝ → ℝ) := ∫ v in strip, bound w v

theorem bound_int {w : ℝ → ℝ} (hw : RegularTest w) :
    IntegrableOn (bound w) strip := by
  have hd := (contDiff_infty_iff_deriv.mp hw.smooth).2.continuous
  exact ((hd.abs.add hw.smooth.continuous.abs).mul continuous_const).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem variation_pos (w : ℝ → ℝ) : 0 ≤ variation w :=
  integral_nonneg fun _ => by unfold bound; positivity

theorem slope_bound (w : ℝ → ℝ) {T v : ℝ} (ht : 1 ≤ T) (hv : v ∈ strip) :
    |slope w T v| ≤ bound w v := by
  have hT := zero_lt_one.trans_le ht
  have hs : 1/T/2 ≤ 1 := by linarith [div_le_self (show (0:ℝ) ≤ 1 by norm_num) ht]
  have he : -((v+1)/T/2) ≤ 4 := by
    have h : -8 ≤ (v+1)/T := (le_div_iff₀ hT).mpr (by linarith [hv.1])
    linarith
  rw [slope,abs_mul,abs_of_pos (Real.exp_pos _),bound]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 1/T/2)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hs)

end PrimeGaps.Sharp
