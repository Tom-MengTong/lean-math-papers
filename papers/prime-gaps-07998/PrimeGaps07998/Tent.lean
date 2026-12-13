import PrimeGaps07998.Witness
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution

/-!
# The cardinal triangle and its exact periodized transform

The square of the transform of the unit box has period sum one by
Parseval on [0,1]. No convention for sinc at the origin is needed.
-/
noncomputable section
namespace PrimeGaps.Fourier
open MeasureTheory Set Complex
open scoped Real FourierTransform Convolution ComplexConjugate

def wave (t x : ℝ) : ℂ := exp (I * (↑(2 * π * t) : ℂ) * x)
def ft (f : ℝ → ℂ) (t : ℝ) : ℂ := transform f (↑(2 * π * t) : ℂ)

theorem ft_eq (f : ℝ → ℂ) (t : ℝ) : ft f t = 𝓕 f (-t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul,mul_comm (exp _)]
  congr 2
  push_cast
  ring

@[simp] theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave,norm_exp,mul_re]

@[fun_prop] theorem wave_cont (t : ℝ) : Continuous (wave t) := by
  unfold wave
  fun_prop

def box : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator (fun _ => 1)
def tent (x : ℝ) : ℝ := max (1 - |x|) 0

theorem box_integrable : Integrable box := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem tent_conv :
    freq tent = box ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y => box (-y)) := by
  funext x
  let s := Icc (0 : ℝ) 1 ∩ Icc x (x+1)
  have he : (fun y => box y * box (-(x-y))) = s.indicator (fun _ => (1:ℂ)) := by
    funext y
    have hx : -(x-y) ∈ Icc (0:ℝ) 1 ↔ y ∈ Icc x (x+1) := by
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [box,indicator,s,mem_inter_iff,hx]
    split_ifs <;> simp_all only [mul_zero,mul_one] <;> tauto
  change (tent x : ℂ) = ∫ y, box y * box (-(x-y))
  rw [he,integral_indicator_const _ (measurableSet_Icc.inter measurableSet_Icc)]
  simp only [Icc_inter_Icc,Real.volume_real_Icc,real_smul,mul_one,tent]
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right hx,min_eq_left (by linarith : (1:ℝ) ≤ x+1),abs_of_nonneg hx]
  · rw [max_eq_left hx,min_eq_right (by linarith : x+1 ≤ (1:ℝ)),abs_of_nonpos hx]
    ring_nf

theorem ft_box_neg (t : ℝ) :
    ft (fun y => box (-y)) t = conj (ft box t) := by
  unfold ft transform
  rw [← integral_conj,← integral_neg_eq_self (fun y : ℝ =>
    box (-y) * exp (I * (↑(2 * π * t) : ℂ) * y)) volume]
  apply integral_congr_ae
  filter_upwards with y
  have hc : conj (box y) = box y := by simp [box,indicator]
  simp only [neg_neg, map_mul,hc,← exp_conj,conj_I,conj_ofReal,ofReal_neg]
  ring_nf

theorem ft_tent (t : ℝ) : ft (freq tent) t = ((‖ft box t‖^2 : ℝ) : ℂ) := by
  rw [tent_conv,ft_eq,Real.fourier_mul_convolution_eq box_integrable box_integrable.comp_neg,
    ← ft_eq,← ft_eq,ft_box_neg,mul_conj,normSq_eq_norm_sq]

theorem ft_box (t : ℝ) : ft box t = ∫ x in (0 : ℝ)..1, wave t x := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (0:ℝ) 1 <;> simp [box,hx,wave]

theorem box_coeff (t : ℝ) (i : ℤ) :
    fourierCoeffOn (show (0:ℝ) < 1 by exact zero_lt_one) (wave t) i = ft box (t-i) := by
  rw [fourierCoeffOn_eq_integral,ft_box,sub_zero,div_one,one_smul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply,smul_eq_mul,wave,wave,← exp_add]
  congr 1
  push_cast
  ring

theorem box_parseval (t : ℝ) : HasSum (fun i : ℤ => ‖ft box (t+i)‖^2) 1 := by
  have hm : MemLp (wave t) 2 (volume.restrict (Ioc 0 1)) :=
    MemLp.of_bound (wave_cont t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (wave_norm _ _).le)
  have h := hasSum_sq_fourierCoeffOn (show (0:ℝ) < 1 from zero_lt_one) hm
  have he := (Equiv.neg ℤ).hasSum_iff.mpr h
  simpa [Function.comp_def,box_coeff] using he

end PrimeGaps.Fourier
