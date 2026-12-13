import PrimeGaps07998.AngularWeight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Laplace inversion of a single vertical resolvent with the angular convention.
Both signs are evaluated, even for a non-even complex test. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Complex MeasureTheory Filter Set

theorem Test.rt_cont {k : ℝ → ℂ} (hk : Test k) : Continuous (rt k) := by
  rw [show rt k = _ from funext (Test.rt_eq k)]
  exact (Fourier.ft_cont hk.integ).comp (continuous_id.div_const _)

namespace PositiveSide

def res (a b t : ℝ) : ℂ := ((a:ℂ) + I*t*b)⁻¹
def packet (k : ℝ → ℂ) (a b t u : ℝ) : ℂ :=
  rt k t * exp ((-((a:ℂ)+I*t*b))*u)

theorem laplace {a : ℝ} (ha : 0 < a) (b t : ℝ) (k : ℝ → ℂ) :
    (∫ u in Ioi (0:ℝ), packet k a b t u) = rt k t * res a b t := by
  have hc : (-((a:ℂ)+I*t*b)).re < 0 := by simp [ha]
  unfold packet res
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hc]
  rw [ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq,one_div]

theorem packet_integ {k : ℝ → ℂ} (hk : Test k) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (Function.uncurry (packet k a b)) (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hl : Integrable (fun x => Real.exp (-a*x)) (volume.restrict (Ioi (0:ℝ))) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hc : Continuous (Function.uncurry (packet k a b)) := by
    unfold Function.uncurry packet
    have hr := hk.rt_cont
    fun_prop
  apply (hk.rt_integ.norm.mul_prod hl).mono' hc.aestronglyMeasurable
  filter_upwards with z
  simp [Function.uncurry,packet,norm_exp]

theorem res_integ {k : ℝ → ℂ} (hk : Test k) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun t => rt k t * res a b t) := by
  simpa only [Function.uncurry_apply_pair,laplace ha] using (packet_integ hk ha b).integral_prod_left

theorem inverse_packet {k : ℝ → ℂ} (hk : Test k) (a b u : ℝ) :
    (twoPi:ℂ)⁻¹ * (∫ t, packet k a b t u) = k (b*u) * ↑(Real.exp (-a*u)) := by
  have h : (fun t => packet k a b t u) =
      (fun t => rt (translate k (b*u)) t * (Real.exp (-a*u):ℂ)) := by
    funext t
    rw [packet,rt,rt,transform_translate,mul_assoc (transform _ _) _ _,ofReal_exp,← exp_add,
      ofReal_mul,ofReal_mul,ofReal_neg]
    congr 2
    ring
  rw [h,integral_mul_const,← mul_assoc,(hk.shift _).inverse]
  simp [translate]

theorem resolvent {k : ℝ → ℂ} (hk : Test k) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (twoPi:ℂ)⁻¹ * (∫ t, rt k t * res a b t) =
      ∫ u in Ioi (0:ℝ), k (b*u) * ↑(Real.exp (-a*u)) := by
  simp_rw [← laplace ha b _ k]
  rw [integral_integral_swap (packet_integ hk ha b),← integral_const_mul]
  simp_rw [inverse_packet hk]

end PositiveSide
end PrimeGaps
