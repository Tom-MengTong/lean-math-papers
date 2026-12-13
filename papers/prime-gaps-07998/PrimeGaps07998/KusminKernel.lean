import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A telescoping kernel for the first derivative test. The variation
is exactly one real monotone difference, not a sum of pointwise errors. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Real
open scoped ComplexConjugate

def e (x : ℝ) := Complex.exp ((↑(2*(π*x)) : ℂ) * Complex.I)

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  rw [e,e,← Complex.exp_conj]
  congr 1
  simp only [mul_neg,Complex.ofReal_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]

@[simp] theorem e_int (n : ℤ) : e n = 1 := by
  rw [e,← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem e_period (x : ℝ) (k : ℤ) : e (x-k) = e x := by
  rw [sub_eq_add_neg,← Int.cast_neg,e_add,e_int,mul_one]

def v (x : ℝ) := -cos (π*x) / (2*sin (π*x))
def kernel (x : ℝ) : ℂ := ↑(-(1:ℝ)/2) + ↑(v x) * Complex.I

theorem sin_cut {δ x : ℝ} (hd : 0 < δ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
    2 * δ ≤ sin (π*x) := by
  have aux (y : ℝ) (ha : δ ≤ y) (hb : y ≤ 1/2) : 2*δ ≤ sin (π*y) := by
    have hh := le_sin_mul (x := 2*y) (by linarith) (by linarith)
    rw [show π/2*(2*y) = π*y by ring] at hh
    linarith
  rcases le_total x (1/2) with h|h
  · exact aux x hl h
  · rw [← sin_pi_sub,show π-π*x=π*(1-x) by ring]
    exact aux (1-x) (by linarith) (by linarith)

theorem v_le {δ x : ℝ} (hd : 0 < δ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
    |v x| ≤ 1/δ := by
  have hh := sin_cut hd hl hu
  have hp : 0 < 2 * sin (π*x) := by linarith
  rw [v,abs_div,abs_neg,abs_of_pos hp,div_le_div_iff₀ hp hd]
  nlinarith [abs_cos_le_one (π*x)]

theorem v_incr {x y : ℝ} (hx : 0 < x) (hy : y < 1) (he : x ≤ y) : v x ≤ v y := by
  have hp := Real.pi_pos
  have h : π*y < π := mul_lt_of_lt_one_right hp hy
  have hu := mul_le_mul_of_nonneg_left he hp.le
  have hx' := sin_pos_of_pos_of_lt_pi (mul_pos hp hx) (hu.trans_lt h)
  have hy' := sin_pos_of_pos_of_lt_pi (mul_pos hp (hx.trans_le he)) h
  have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu)
    (show π*y-π*x ≤ π by linarith [mul_pos hp hx])
  rw [Real.sin_sub] at hs
  rw [v,v,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem kernel_le {δ x : ℝ} (hd : 0 < δ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
    ‖kernel x‖ ≤ 2/δ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Complex.norm_I,mul_one]
  have h : (1:ℝ)/2 ≤ 1/δ := by rw [le_div_iff₀ hd]; linarith
  rw [show |-(1:ℝ)/2| = 1/2 by norm_num]
  rw [show (2:ℝ)/δ = 1/δ + 1/δ by ring]
  exact add_le_add h (v_le hd hl hu)

theorem kernel_change (x y : ℝ) :
    ‖kernel y - kernel x‖ = |v y - v x| := by
  rw [kernel,kernel,add_sub_add_left_eq_sub,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem kernel_mul {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    (e x - 1) * kernel x = 1 := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx)
    (mul_lt_of_lt_one_right Real.pi_pos hu)
  have hc : cos (2*(π*x)) - 1 = -2 * sin (π*x)^2 := by
    rw [cos_two_mul']; linarith [sin_sq_add_cos_sq (π*x)]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,e,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,sub_zero,hc,Real.sin_two_mul,
      kernel,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,
      Complex.I_re,Complex.I_im,v]
    field_simp
    nlinarith [sin_sq_add_cos_sq (π*x)]
  · simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,e,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,sub_zero,hc,Real.sin_two_mul,
      kernel,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
      Complex.I_re,Complex.I_im,v]
    field_simp
    ring

end PrimeGaps.Osc
