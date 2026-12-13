import PrimeGaps07998.Area
import Mathlib.Analysis.Convex.Deriv

/-!
# Absolute trapezoid bound without differentiability at the zeros

If the second derivative is bounded in absolute value by M, then
|f(x)| + M x²/2 is convex. Only its secants need to be integrated.
-/
noncomputable section
open MeasureTheory Set
namespace PrimeGaps.Quad

theorem chord {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) {a b x : ℝ} (hab : a < b)
    (ha : a ≤ x) (hb : x ≤ b) : f x + f (a+b-x) ≤ f a + f b := by
  let r := (b-x)/(b-a)
  let s := (x-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hb) hd.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ha) hd.le
  have he : r+s = 1 := by unfold r s; field_simp; ring
  have hu := h.2 (mem_univ a) (mem_univ b) hr hs he
  have hv := h.2 (mem_univ b) (mem_univ a) hr hs he
  simp only [smul_eq_mul] at hu hv
  rw [show r*a+s*b = x by unfold r s; field_simp; ring] at hu
  rw [show r*b+s*a = a+b-x by unfold r s; field_simp; ring] at hv
  calc
    _ ≤ (r*f a + s*f b) + (r*f b + s*f a) := add_le_add hu hv
    _ = (r+s)*(f a+f b) := by ring
    _ = _ := by rw [he,one_mul]

theorem half_sum {f : ℝ → ℝ} (hc : Continuous f) (h : ConvexOn ℝ univ f)
    {a b : ℝ} (hab : a < b) : (∫ x in a..b, f x) ≤ (b-a)*(f a+f b)/2 := by
  have hr : Continuous (fun x => f (a+b-x)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((hc.add hr).intervalIntegrable a b) (intervalIntegrable_const (c := f a + f b))
    (fun x hx => chord h hab hx.1 hx.2)
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (hc.intervalIntegrable a b) (hr.intervalIntegrable a b),
    intervalIntegral.integral_comp_sub_left f (a+b),add_sub_cancel_right,add_sub_cancel_left,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  linarith only [hi]

def Lifted (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ConvexOn ℝ univ (fun x => |f x| + M/2*x^2)

theorem cell {f : ℝ → ℝ} {M : ℝ} (hc : Continuous f) (h : Lifted f M)
    {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, |f x|) ≤ (b-a)*(|f a|+|f b|)/2 + M*(b-a)^3/12 := by
  have hp : Continuous (fun x : ℝ => M/2*x^2) := by fun_prop
  have hi := half_sum (hc.abs.add hp) h hab
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (hc.abs.intervalIntegrable a b) (hp.intervalIntegrable a b),
    intervalIntegral.integral_const_mul,integral_pow] at hi
  norm_num at hi
  linarith only [hi]

end PrimeGaps.Quad
