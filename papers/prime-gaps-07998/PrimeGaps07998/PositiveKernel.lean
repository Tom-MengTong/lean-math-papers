import PrimeGaps07998.Tube

/-!
# A compactly supported smooth function with positive Fourier mass

The kernel is an autocorrelation. Its mass is obtained by Fourier inversion.
All scale choices are made after fixing the test and the accuracy.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Complex Set Filter
open scoped ContDiff FourierTransform SchwartzMap Real ComplexConjugate Topology

theorem ft_inv (f : ℝ → ℂ) : ft f = 𝓕⁻ f := by
  funext t
  rw [ft_eq, Real.fourierInv_eq_fourier_neg]

theorem ft_at_zero (f : ℝ → ℝ) : ft (freq f) 0 = ↑(∫ x, f x) := by
  simp only [ft, transform, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, freq]
  exact integral_complex_ofReal

theorem inversion_at_zero {f : ℝ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (h : Integrable (ft f)) : (∫ t, ft f t) = f 0 := by
  rw [ft_inv] at h ⊢
  have hh : Integrable (𝓕 f) := by
    have he := h.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using he
  have he := congrFun (hf.fourier_fourierInv_eq hi hh) 0
  rw [Real.fourier_real_eq_integral_exp_smul] at he
  simpa using he

theorem conj_ft_even {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    conj (ft (freq f) t) = ft (freq f) t := by
  unfold ft transform
  rw [← integral_conj,← integral_neg_eq_self (fun y : ℝ =>
    freq f y * exp (I * (↑(2*π*t):ℂ) * y)) volume]
  apply integral_congr_ae
  filter_upwards with y
  simp only [freq,hf _,map_mul,← exp_conj,conj_I,conj_ofReal,ofReal_neg]
  ring_nf

/-- This bump is fixed independently of the chosen test. -/
def φ₀ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def rho := φ₀.normed volume
def autocorr := smooth φ₀ rho
def kernel (t : ℝ) : ℝ := ‖ft (freq rho) t‖ ^ 2

theorem rho_int : Integrable rho := φ₀.integrable_normed
theorem rho_diff : ContDiff ℝ ∞ rho := φ₀.contDiff_normed
theorem auto_diff : ContDiff ℝ ∞ autocorr := smooth_diff φ₀ rho_diff.continuous
theorem auto_supp : HasCompactSupport autocorr := smooth_compact φ₀ φ₀.hasCompactSupport_normed
theorem kernel_pos (t : ℝ) : 0 ≤ kernel t := sq_nonneg _

theorem ft_auto (t : ℝ) : ft (freq autocorr) t = ↑(kernel t) := by
  rw [autocorr,smooth_ft φ₀ rho_int]
  change ft (freq rho) t * ft (freq rho) t = _
  have he := conj_ft_even (f := rho) (fun y => φ₀.normed_neg y) t
  simpa only [he,normSq_eq_norm_sq,kernel] using (mul_conj (ft (freq rho) t))

theorem kernel_cont : Continuous kernel := (ft_cont rho_int.ofReal).norm.pow 2

theorem kernel_int : Integrable kernel := by
  obtain ⟨g,hg⟩ := freq_schwartz auto_diff auto_supp
  have h : Integrable (ft (freq autocorr)) := hg ▸ g.integrable
  have he : ft (freq autocorr) = freq kernel := funext ft_auto
  rw [he] at h
  have hx : Integrable (fun y => (freq kernel y).re) := h.re
  simpa only [freq,Complex.ofReal_re] using hx

theorem auto_mass : (∫ t, kernel t) = autocorr 0 := by
  have he : ft (freq autocorr) = freq kernel := funext ft_auto
  have hc : Continuous (freq autocorr) := continuous_ofReal.comp auto_diff.continuous
  have hs : Integrable (freq autocorr) :=
    (auto_diff.continuous.integrable_of_hasCompactSupport auto_supp).ofReal
  have hm := inversion_at_zero hc hs (by rw [he]; exact kernel_int.ofReal)
  rw [he] at hm
  unfold freq at hm
  rw [integral_complex_ofReal] at hm
  exact ofReal_injective hm

theorem auto_pos : 0 < autocorr 0 := by
  rw [← auto_mass]
  refine integral_pos_of_integrable_nonneg_nonzero (x := 0) kernel_cont kernel_int kernel_pos ?_
  rw [kernel,ft_at_zero,rho,φ₀.integral_normed]
  norm_num

theorem kernel_capture :
    Tendsto (fun r : ℝ => ∫ t in Icc (-r) r, kernel t) atTop (𝓝 (autocorr 0)) := by
  have h : (⋃ r : ℝ, Icc (-r) r) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨|x|,abs_le.mp le_rfl⟩
  have ht := tendsto_setIntegral_of_monotone (s := fun r : ℝ => Icc (-r) r)
    (fun _ => measurableSet_Icc)
    (fun _ _ hr => Icc_subset_Icc (neg_le_neg hr) hr) kernel_int.integrableOn
  rwa [h,setIntegral_univ,auto_mass] at ht

end PrimeGaps.Fourier
