import PrimeGaps07998.SmoothSpectrum

/-!
# A quadratic upper weight for the real archimedean integral

The public vertical Stirling estimate will supply GammaControl. The
cost of the quadratic term is evaluated by an exact second derivative
of the compact spectrum, including after every translation.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open MeasureTheory Complex Filter
open scoped ContDiff Real

def qWeight (A T t : ℝ) := A + (t/T)^2

def GammaControl : Prop :=
  Continuous gammaWeight ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
    ∀ t : ℝ, |gammaWeight t| ≤ qWeight (Real.log T + C) T t

def weighted (m : ℝ → ℂ) (g : ℝ → ℝ) (t : ℝ) : ℂ := rt m t * (g t:ℂ)

def angular (m : ℝ → ℂ) (g : ℝ → ℝ) :=
  (twoPi:ℂ)⁻¹ * ∫ t : ℝ, weighted m g t

theorem angular_gamma (k : ℝ → ℂ) : angular k gammaWeight = arch k := by
  rw [angular,arch,twoPi,ofReal_mul,ofReal_ofNat,one_div]
  rfl

namespace Test

variable {m : ℝ → ℂ} (hm : Test m)
include hm

theorem weighted_int {g : ℝ → ℝ} (hg : Continuous g) {A T : ℝ}
    (hb : ∀ t, |g t| ≤ qWeight A T t) : Integrable (weighted m g) := by
  have hh := (hm.rt_integ.norm.const_mul A).add (hm.moment_int.div_const (T^2))
  refine hh.mono' (hm.rt_integ.aestronglyMeasurable.mul
    (continuous_ofReal.comp hg).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [weighted,norm_mul,norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply,qWeight,div_pow]
  ring

theorem weighted_q {A : ℝ} (ha : 0 ≤ A) (T : ℝ) :
    Integrable (weighted m (qWeight A T)) := by
  apply hm.weighted_int (A := A) (T := T) (by unfold qWeight; fun_prop)
  exact fun _ => (abs_of_nonneg (add_nonneg ha (sq_nonneg _))).le

theorem shifted_q_transform {T : ℝ} (ht : 0 < T) (q A t : ℝ) :
    weighted (translate (dilate m T) q) (qWeight A T) t =
      (A:ℂ) * rt (translate (dilate m T) q) t -
      rt (translate (dilate (deriv (deriv m)) T) q) t := by
  simp only [weighted,rt,transform_translate,transform_dilate _ ht]
  have hs := hm.rt_second (t/T)
  unfold rt at hs
  rw [hs,qWeight,ofReal_add,ofReal_pow]
  ring

theorem shifted_q {T : ℝ} (ht : 0 < T) (q A : ℝ) :
    angular (translate (dilate m T) q) (qWeight A T) =
      (A:ℂ) * dilate m T q - dilate (deriv (deriv m)) T q := by
  have h := (hm.scale ht).shift q
  have h' := (hm.derivative.derivative.scale ht).shift q
  unfold angular
  simp_rw [hm.shifted_q_transform ht]
  rw [integral_sub (h.rt_integ.const_mul _) h'.rt_integ,integral_const_mul,
    mul_sub,mul_left_comm _ (A:ℂ),h.inverse,h'.inverse]
  simp only [translate,zero_add]

end Test
end PrimeGaps
