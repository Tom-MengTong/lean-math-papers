import OGMoment
import NGDecay

open Finset Real Filter FourSelmer.Signs FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Central

def span (h : ℕ) : ℝ := (h:ℝ)^(3/4:ℝ)

variable {h : ℕ}

lemma span_nonneg (h : ℕ) : 0 ≤ span h := by unfold span;positivity

lemma span_sqrt (hh : 1 ≤ h) : √(h:ℝ) ≤ span h := by
  rw [span,sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by norm_num)

lemma span_sq (h : ℕ) : span h ^ 2 = h * √(h:ℝ) := by
  rw [span,sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity),
    show (3/4:ℝ) * (↑(2:ℕ):ℝ) = 1+1/2 by norm_num,
    Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),Real.rpow_one]

lemma twice_le (hh : 16 ≤ h) : 2*span h ≤ (h:ℝ) := by
  have p : (16:ℝ) ≤ h := by exact_mod_cast hh
  have a := sq_sqrt (Nat.cast_nonneg (α:=ℝ) h)
  have b : (4:ℝ) ≤ √h := by nlinarith [sqrt_nonneg (h:ℝ)]
  have c : 4*√h ≤ (h:ℝ) := by nlinarith
  nlinarith [span_sq h,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) h)]

lemma deviation (hh : 0 < h) :
    (∑ k ∈ range (4*h+1), if span h ≤ |(k:ℝ)-2*h| then prob (4*h) k else 0)
      ≤ 2 * exp (-(√h/2)) := by
  have z := two_tail (4*h) (div_nonneg (span_nonneg h) (Nat.cast_nonneg h)) (span h)
  rw [show (↑(4*h):ℝ) * (span h / h)^2/8 - span h / h*span h = -(√h/2) by
      push_cast;field_simp;nlinarith [span_sq h]] at z
  rwa [show (↑(4*h):ℝ)/2 = 2*h by push_cast;ring] at z

lemma deviation_small (n : ℕ) :
    ∀ᶠ h : ℕ in atTop, exp (-(√h/2)) ≤ saving h n := by
  filter_upwards [log_bound 1 (by positivity : (0:ℝ) < 1/(2*(n+1:ℝ))),
    eventually_ge_atTop (1:ℕ)] with h e hh
  rw [pow_one,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at e
  rw [saving,exp_neg,one_div,inv_le_inv₀ (by positivity) (by positivity),
    ←log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
  linarith [log_natCast_nonneg h]

#print axioms deviation
#print axioms deviation_small
end FourSelmer.Central
