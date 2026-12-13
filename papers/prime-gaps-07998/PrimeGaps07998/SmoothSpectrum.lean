import PrimeGaps07998.PositiveKernel

/-!
# Exact second moments for compact spectra

The real parameter in transform is angular frequency. The inverse
at zero retains its factor 1/(2π), while two derivatives contribute -t².
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open MeasureTheory Complex Filter
open scoped FourierTransform Real SchwartzMap ContDiff

structure Test (k : ℝ → ℂ) : Prop where
  diff : ContDiff ℝ ∞ k
  supp : HasCompactSupport k

def rt (k : ℝ → ℂ) (t : ℝ) := transform k t
def twoPi : ℝ := 2 * π
theorem twoPi_pos : 0 < twoPi := by unfold twoPi; positivity

namespace Test
variable {k : ℝ → ℂ} (hk : Test k)
include hk

theorem integ : Integrable k := hk.diff.continuous.integrable_of_hasCompactSupport hk.supp
theorem derivative : Test (deriv k) :=
  ⟨(contDiff_infty_iff_deriv.mp hk.diff).2,hk.supp.deriv⟩
theorem shift (q : ℝ) : Test (translate k q) :=
  ⟨hk.diff.comp (contDiff_id.add contDiff_const),
    hk.supp.comp_homeomorph (Homeomorph.addRight q)⟩
theorem scale {T : ℝ} (hT : 0 < T) : Test (dilate k T) :=
  ⟨hk.diff.comp (contDiff_const.mul contDiff_id),dilate_compact hk.supp hT⟩

theorem ft_integ : Integrable (Fourier.ft k) := by
  rw [Fourier.ft_inv]
  have h := (𝓕⁻ (hk.supp.toSchwartzMap hk.diff)).integrable (μ := volume)
  rw [SchwartzMap.fourierInv_coe] at h
  exact h

omit hk in
theorem rt_eq (k : ℝ → ℂ) (t : ℝ) : rt k t = Fourier.ft k (t/twoPi) := by
  rw [rt,Fourier.ft,twoPi,mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)]

theorem rt_integ : Integrable (rt k) := by
  rw [show rt k = _ from funext (rt_eq k)]
  exact hk.ft_integ.comp_div twoPi_pos.ne'

theorem inverse : ((twoPi : ℂ)⁻¹) * (∫ t, rt k t) = k 0 := by
  simp_rw [rt_eq]
  rw [Measure.integral_comp_div,abs_of_pos twoPi_pos,real_smul,
    Fourier.inversion_at_zero hk.diff.continuous hk.integ hk.ft_integ,
    inv_mul_cancel_left₀ (ofReal_ne_zero.mpr twoPi_pos.ne')]

theorem rt_derivative (t : ℝ) :
    rt (deriv k) t = (-I * t) * rt k t := by
  rw [rt_eq,rt_eq,Fourier.ft_eq,Fourier.ft_eq,Real.fourier_deriv hk.integ
    (hk.diff.differentiable (by simp)) hk.derivative.integ]
  simp only [smul_eq_mul]
  congr 1
  rw [ofReal_neg,ofReal_div,twoPi,ofReal_mul,ofReal_ofNat]
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

theorem rt_second (t : ℝ) : rt (deriv (deriv k)) t = -((t:ℂ)^2) * rt k t := by
  rw [hk.derivative.rt_derivative,hk.rt_derivative,← mul_assoc,← sq,mul_pow,neg_sq,I_sq]
  ring

theorem moment_int : Integrable (fun t : ℝ => t^2 * ‖rt k t‖) := by
  have hi := hk.derivative.derivative.rt_integ.norm
  simpa only [hk.rt_second,norm_mul,norm_neg,norm_pow,norm_real,Real.norm_eq_abs,sq_abs]
    using hi

theorem wave_int (t : ℝ) :
    Integrable (fun x : ℝ => k x * exp (I * t * x)) := by
  refine hk.integ.mono (hk.diff.continuous.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with x
  simp [norm_exp]

end Test
end PrimeGaps
