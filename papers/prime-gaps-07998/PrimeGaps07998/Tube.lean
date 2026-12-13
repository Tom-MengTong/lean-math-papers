import PrimeGaps07998.RoundTest
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Short moving integrals of Schwartz functions

A uniform bound on all integer moments lets us build a smooth compact
majorant later, including at zeros of the original transform.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Set Filter
open scoped ContDiff Convolution FourierTransform SchwartzMap Real

theorem freq_schwartz {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∃ F : 𝓢(ℝ, ℂ), (F : ℝ → ℂ) = ft (freq w) := by
  have hs : HasCompactSupport (freq w) := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (freq w) := Complex.ofRealCLM.contDiff.comp hw
  refine ⟨𝓕⁻ (hs.toSchwartzMap hd), ?_⟩
  rw [SchwartzMap.fourierInv_coe]
  funext t
  rw [Real.fourierInv_eq_fourier_neg,ft_eq]
  rfl

def tube (F : 𝓢(ℝ, ℂ)) (d x : ℝ) : ℝ := ∫ u in Icc (-d) d, ‖F (x-u)‖

theorem tube_nonneg (F : 𝓢(ℝ, ℂ)) (d x : ℝ) : 0 ≤ tube F d x :=
  integral_nonneg fun _ => norm_nonneg _

theorem tube_aux {g : ℝ → ℝ} (hg : Integrable g) (d : ℝ) :
    Integrable (fun x => ∫ u in Icc (-d) d, g (x-u)) := by
  have h1 : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-d) d)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hh := (h1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg).integral_prod_left
  change Integrable (fun x => ∫ u in Icc (-d) d, (1:ℝ) * g (x-u)) at hh
  simpa only [one_mul] using hh

theorem tube_int (F : 𝓢(ℝ, ℂ)) (d : ℝ) : Integrable (tube F d) :=
  tube_aux F.integrable.norm d

theorem tube_mass (F : 𝓢(ℝ, ℂ)) {d : ℝ} (hd : 0 ≤ d) :
    (∫ x, tube F d x) = 2*d * ∫ x, ‖F x‖ := by
  have h1 : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-d) d)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hh := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) h1
    (F.integrable (μ := volume)).norm
  change (∫ x, ∫ u in Icc (-d) d, (1:ℝ) * ‖F (x-u)‖) =
    (∫ _ in Icc (-d) d, (1:ℝ)) * ∫ x, ‖F x‖ at hh
  simp only [one_mul,setIntegral_const,Measure.real,Real.volume_Icc,sub_neg_eq_add,
    ENNReal.toReal_ofReal (show 0 ≤ 2*d by positivity),smul_eq_mul,mul_one,← two_mul] at hh
  exact hh

theorem shift_weight {d u : ℝ} (hd : d ≤ 1) (hu : u ∈ Icc (-d) d) (x : ℝ) (n : ℕ) :
    ‖x‖^n ≤ 2^n * (1 + ‖x-u‖^n) := by
  have hh : ‖x‖ ≤ ‖x-u‖ + 1 := by
    have hb := norm_add_le (x-u) u
    rw [sub_add_cancel] at hb
    exact hb.trans (add_le_add_right ((Real.norm_eq_abs u).le.trans
      ((abs_le.mpr hu).trans hd)) _)
  rcases le_total ‖x-u‖ 1 with h | h
  · refine (pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ 2 by linarith) n).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · refine (pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ 2*‖x-u‖ by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem tube_moment (F : 𝓢(ℝ, ℂ)) {d : ℝ} (hd : d ≤ 1) (n : ℕ) :
    Integrable (fun x => ‖x‖^n * tube F d x) := by
  let g (x : ℝ) := (2:ℝ)^n * (‖F x‖ + ‖x‖^n * ‖F x‖)
  have hg : Integrable g := (F.integrable.norm.add (F.integrable_pow_mul volume n)).const_mul _
  refine (tube_aux hg d).mono'
    (((continuous_id.norm.pow n).aestronglyMeasurable).mul (tube_int F d).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (tube_nonneg F d x)),
    tube,← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg (by positivity)
    (norm_nonneg _)) (hg.comp_sub_left x).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  refine (mul_le_mul_of_nonneg_right (shift_weight hd hu x n) (norm_nonneg _)).trans_eq ?_
  unfold g
  ring

end PrimeGaps.Fourier
