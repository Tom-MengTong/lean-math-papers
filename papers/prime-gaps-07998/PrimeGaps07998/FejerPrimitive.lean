import PrimeGaps07998.FejerSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The sawtooth primitive and its derivative. The value t = 0 is kept,
not replaced by the midpoint of the two one-sided limits. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Real Finset Osc

def coeff (J k : ℕ) := -gain J k / (π*k)
def poly (J : ℕ) (t : ℝ) := ∑ k ∈ Icc 1 J, coeff J k * (e (k*t)).im
def error (J : ℕ) (t : ℝ) := poly J t - (t-1/2)

theorem coeff_bound {k J : ℕ} (hk : k ∈ Icc 1 J) : |coeff J k| ≤ 1/(k:ℝ) := by
  have hn : (0:ℝ) < k := by exact_mod_cast (show 0 < k from (mem_Icc.mp hk).1)
  rw [coeff,abs_div,abs_neg,abs_of_nonneg (gain_le hk).1,abs_of_pos (by positivity)]
  exact div_le_div₀ zero_le_one (gain_le hk).2 hn
    (le_mul_of_one_le_left hn.le (by linarith [Real.pi_gt_three]))

theorem at_zero (J : ℕ) : error J 0 = 1/2 := by simp [error,poly]

theorem at_half (J : ℕ) : error J (1/2) = 0 := by
  have h (k : ℕ) : (e (k*(1/2))).im = 0 := by
    rw [imag_e,show 2*(π*(k*(1/2))) = k*π by ring,sin_nat_mul_pi]
  simp only [error,poly,h,mul_zero,sum_const_zero,sub_self]

theorem term_deriv {J k : ℕ} (hk : k ∈ Icc 1 J) (t : ℝ) :
    HasDerivAt (fun x : ℝ => coeff J k * (e (k*x)).im)
      (-2 * (gain J k * (e (k*t)).re)) t := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k from (mem_Icc.mp hk).1)
  have hπ := pi_pos
  simp only [imag_e,real_e]
  convert (((((hasDerivAt_id' t).const_mul (k:ℝ)).const_mul π).const_mul 2).sin.const_mul
    (coeff J k)) using 1
  rw [coeff]
  field_simp

theorem error_deriv {J : ℕ} (hj : 0 < J) (t : ℝ) :
    HasDerivAt (error J) (-F J t) t := by
  have h : HasDerivAt (poly J)
      (∑ k ∈ Icc 1 J, -2 * (gain J k * (e (k*t)).re)) t :=
    HasDerivAt.fun_sum fun k hk => term_deriv hk t
  unfold error
  convert h.fun_sub ((hasDerivAt_id' t).sub_const (1/2)) using 1
  rw [expansion hj,← mul_sum]
  ring

end PrimeGaps.Fejer
