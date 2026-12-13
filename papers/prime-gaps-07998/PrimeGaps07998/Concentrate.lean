import PrimeGaps07998.ProductTransform

/-! Rescale the compact autocorrelation and normalize by the captured
mass. The positive kernel then has mass exactly one on [-d,d]. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Complex Set Filter
open scoped ContDiff Real Topology

def captured (r : ℝ) := ∫ t in Icc (-r) r, kernel t
def localKernel (s b v : ℝ) := s⁻¹ * kernel (v/s) / b
def cutoffFreq (s b : ℝ) (x : ℝ) := dilate (freq autocorr) s x / (b:ℂ)

theorem cutoff_smooth (s b : ℝ) : ContDiff ℝ ∞ (cutoffFreq s b) := by
  have hh : ContDiff ℝ ∞ (freq autocorr) := ofRealCLM.contDiff.comp auto_diff
  unfold cutoffFreq
  simp only [div_eq_mul_inv]
  exact (hh.comp (contDiff_const.mul contDiff_id)).mul contDiff_const

theorem cutoff_support {s : ℝ} (hs : 0 < s) (b : ℝ) : HasCompactSupport (cutoffFreq s b) := by
  have h := dilate_compact (auto_supp.comp_left (g := Complex.ofReal) ofReal_zero) hs
  exact h.comp_left (g := fun z : ℂ => z / b) (zero_div _)

theorem ft_cutoff {s : ℝ} (hs : 0 < s) (b v : ℝ) :
    ft (cutoffFreq s b) v = ↑(localKernel s b v) := by
  have he : ft (cutoffFreq s b) v = ft (dilate (freq autocorr) s) v / (b:ℂ) := by
    rw [ft,ft,transform,transform,← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [cutoffFreq,div_mul_eq_mul_div]
  rw [he,ft,transform_dilate _ hs,show 2*π*v/s = 2*π*(v/s) by ring,
    ← ft,ft_auto,localKernel,ofReal_div,ofReal_mul]

theorem local_nonneg {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (v : ℝ) :
    0 ≤ localKernel s b v :=
  div_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) (kernel_pos _)) hb.le

theorem local_upper {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (v : ℝ) :
    localKernel s b v ≤ s⁻¹ / b := by
  have hh : kernel (v/s) ≤ 1 := by
    simpa only [one_pow,kernel,rho] using pow_le_pow_left₀ (norm_nonneg _) (bump_ft φ₀ (v/s)) 2
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh) hb.le

theorem captured_eq {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hb : 0 < captured r) :
    (∫ v in Icc (-d) d, localKernel (d/r) (captured r) v) = 1 := by
  have h := intervalIntegral.inv_smul_integral_comp_div (a := -d) (b := d) kernel (d/r)
  rw [smul_eq_mul,neg_div,show d/(d/r) = r by field_simp] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hd.le)]
  simp only [localKernel,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,h]
  rw [intervalIntegral.integral_of_le (neg_le_self hr.le),← integral_Icc_eq_integral_Ioc]
  exact div_self hb.ne'

theorem select_kernel {A B : ℝ} (hab : A < B) {d : ℝ} (hd : 0 < d) :
    ∃ s b : ℝ, 0 < s ∧ 0 < b ∧
      (∫ v in Icc (-d) d, localKernel s b v) = 1 ∧ autocorr 0 / b * A < B := by
  have hc : Tendsto captured atTop (𝓝 (autocorr 0)) := kernel_capture
  have hh : Tendsto (fun r => autocorr 0 / captured r * A) atTop (𝓝 A) := by
    have ha : Tendsto (fun _ : ℝ => autocorr 0) atTop (𝓝 (autocorr 0)) := tendsto_const_nhds
    simpa only [div_self auto_pos.ne',one_mul,Pi.div_apply] using (ha.div hc auto_pos.ne').mul_const A
  obtain ⟨r,hr,hb,hn⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hc.eventually (lt_mem_nhds auto_pos)).and (hh.eventually (gt_mem_nhds hab)))).exists
  exact ⟨d/r,captured r,div_pos hd hr,hb,captured_eq hr hd hb,hn⟩

end PrimeGaps.Fourier
