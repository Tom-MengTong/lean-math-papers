import PrimeGaps07998.Concentrate

/-!
# Smooth compact majorants for the actual Weil interface

A positive convolution of the local envelope dominates everywhere.
The real-axis integral is controlled by the exact normalization at zero.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Complex Set Filter
open scoped FourierTransform Real SchwartzMap ContDiff

theorem joint_int {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {g : ℝ → ℝ}
    (hg : Integrable g) (hn : ∀ y, 0 ≤ g y) (t : ℝ) :
    Integrable (fun v => localKernel s b v * g (t-v)) := by
  have hc : Continuous (localKernel s b) :=
    (continuous_const.mul (kernel_cont.comp (continuous_id.div_const s))).div_const _
  have hi := hg.comp_sub_left t
  refine (hi.const_mul (s⁻¹/b)).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (local_nonneg hs hb v) (hn _))]
  exact mul_le_mul_of_nonneg_right (local_upper hs hb _) (hn _)

theorem local_dom {s b d : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hm : (∫ v in Icc (-d) d, localKernel s b v) = 1) (F : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ‖F t‖ ≤ ∫ v, localKernel s b v * envelope F d (t-v) := by
  have h := joint_int hs hb (envelope_int F d) (envelope_nonneg _ _) t
  calc
    _ = ∫ v in Icc (-d) d, localKernel s b v * ‖F t‖ := by
      rw [integral_mul_const,hm,one_mul]
    _ ≤ ∫ v in Icc (-d) d, localKernel s b v * envelope F d (t-v) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun v =>
        mul_nonneg (local_nonneg hs hb v) (norm_nonneg _)) h.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact mul_le_mul_of_nonneg_left
        (envelope_dominates F (by rw [sub_sub_cancel]; exact abs_le.mpr hv))
        (local_nonneg hs hb v)
    _ ≤ _ := setIntegral_le_integral h (Eventually.of_forall fun v =>
      mul_nonneg (local_nonneg hs hb v) (envelope_nonneg _ _ _))

theorem ft_majorant {s b : ℝ} (hs : 0 < s) {g : ℝ → ℝ} (hg : Integrable g) (t : ℝ) :
    ft (productTest (cutoffFreq s b) g) t =
      ↑(∫ v, localKernel s b v * g (t-v)) := by
  have hk : Integrable (cutoffFreq s b) := (cutoff_smooth s b).continuous.integrable_of_hasCompactSupport (cutoff_support hs b)
  rw [product_ft hk hg,← integral_complex_ofReal]
  simp only [ft_cutoff hs,ofReal_mul]

theorem ft_rescale (k : ℝ → ℂ) (t : ℝ) :
    transform k t = ft k (t/(2*π)) := by
  rw [ft,mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)]

theorem majorant_exists {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {ε : ℝ} (he : 0 < ε) : ∃ m, ContDiff ℝ ∞ m ∧ Majorant w m ε := by
  obtain ⟨F,hF⟩ := freq_schwartz hw hc
  obtain ⟨d,hd,hd',ha⟩ := choose_envelope F he
  obtain ⟨s,b,hs,hb,hm,hr⟩ := select_kernel ha hd
  let g := envelope F d
  let m := productTest (cutoffFreq s b) g
  have hi : Integrable g := envelope_int F d
  have hdif : ContDiff ℝ ∞ m := product_smooth (cutoff_smooth _ _) F hd'
  refine ⟨m,hdif,hdif.of_le (by simp),product_compact (cutoff_support hs b) g,?_,?_,?_⟩
  · intro t
    unfold m
    rw [ft_rescale,ft_majorant hs hi,ofReal_re]
  · intro t
    rw [ft_rescale,ft_rescale,← hF]
    unfold m
    rw [ft_majorant hs hi,ofReal_re]
    exact local_dom hs hb hm F _
  · have hval : (data w).norm = (∫ t, ‖F t‖) := by rw [hF]; rfl
    unfold m
    rw [product_zero,cutoffFreq,dilate,mul_zero,freq,← ofReal_div,← ofReal_mul,
      ofReal_re,hval]
    exact hr.le

end PrimeGaps.Fourier
