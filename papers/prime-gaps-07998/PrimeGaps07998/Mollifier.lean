import PrimeGaps07998.Fold
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# A smooth compact test with no increase in Fourier cost

Both sides of the convolution identity use Lebesgue measure on ℝ.
The sign in the transform is handled by ft_eq on both factors.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory ContinuousLinearMap
open scoped Convolution FourierTransform ContDiff

def smooth (φ : ContDiffBump (0:ℝ)) (f : ℝ → ℝ) : ℝ → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ] f

variable (φ : ContDiffBump (0:ℝ)) {f : ℝ → ℝ}

theorem smooth_diff (hf : Continuous f) : ContDiff ℝ ∞ (smooth φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.locallyIntegrable

theorem smooth_compact (hf : HasCompactSupport f) : HasCompactSupport (smooth φ f) :=
  φ.hasCompactSupport_normed.convolution _ hf

theorem smooth_value (hf : Integrable f) : (data (smooth φ f)).value = (data f).value := by
  change (∫ x, (φ.normed volume ⋆[lsmul ℝ ℝ] f) x) = ∫ x, f x
  rw [integral_convolution _ φ.integrable_normed hf,φ.integral_normed,lsmul_apply,one_smul]

theorem smooth_even (hf : Function.Even f) : Function.Even (smooth φ f) := by
  intro x
  unfold smooth convolution
  rw [← integral_neg_eq_self (fun y => lsmul ℝ ℝ (φ.normed volume y) (f (-x-y))) volume]
  simp only [φ.normed_neg,show ∀ y : ℝ, -x - -y = -(x-y) by intro y; ring,hf _]

theorem smooth_freq (f : ℝ → ℝ) :
    freq (smooth φ f) = freq (φ.normed volume) ⋆[mul ℂ ℂ] freq f := by
  funext x
  unfold freq smooth convolution
  rw [← integral_complex_ofReal]
  simp only [lsmul_apply,smul_eq_mul,Complex.ofReal_mul]
  rfl

theorem bump_ft (t : ℝ) : ‖ft (freq (φ.normed volume)) t‖ ≤ 1 := by
  change ‖∫ x, (↑(φ.normed volume x):ℂ) * wave t x‖ ≤ 1
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _),
    wave_norm,mul_one,φ.integral_normed,le_refl]

theorem smooth_ft (hf : Integrable f) (t : ℝ) :
    ft (freq (smooth φ f)) t = ft (freq (φ.normed volume)) t * ft (freq f) t := by
  rw [smooth_freq,ft_eq,ft_eq,ft_eq]
  exact Real.fourier_mul_convolution_eq φ.integrable_normed.ofReal hf.ofReal _

theorem smooth_bound (hf : Integrable f) (t : ℝ) :
    ‖ft (freq (smooth φ f)) t‖ ≤ ‖ft (freq f) t‖ := by
  rw [smooth_ft φ hf,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump_ft φ t)

theorem smooth_norm (hf : Integrable f) (ht : Integrable (ft (freq f))) :
    (data (smooth φ f)).norm ≤ (data f).norm := by
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ht.norm (Filter.Eventually.of_forall (smooth_bound φ hf))

end PrimeGaps.Fourier
