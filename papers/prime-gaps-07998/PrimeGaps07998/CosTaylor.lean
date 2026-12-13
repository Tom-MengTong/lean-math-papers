import PrimeGaps07998.Packed
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Real Taylor bounds for the rotation table and the local polynomial. -/
noncomputable section
open Finset Set
open scoped Real
namespace PrimeGaps.Fourier.Cert

theorem iter_cos (n : ℕ) (a : ℝ) :
    iteratedDeriv n Real.cos a = Real.cos (a + n*(π/2)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv n Real.cos =
      (fun t => Real.cos (t+n*(π/2))) from funext ih]
    have h := ((hasDerivAt_id' a).add_const (n*(π/2))).cos.deriv
    rw [h,Nat.cast_succ,add_mul,one_mul,← add_assoc,Real.cos_add_pi_div_two,mul_one]

def localPoly (a x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, Real.cos (a+k*(π/2))*x^k / (Nat.factorial k:ℝ)

theorem local_error (a x : ℝ) (n : ℕ) :
    |Real.cos (a+x) - localPoly a x (n+1)| ≤ |x|^(n+1) / (Nat.factorial (n+1):ℝ) := by
  by_cases hz : x = 0
  · subst x
    rw [localPoly,Finset.sum_eq_single_of_mem 0 (by simp) (by intro k _ hk; simp [zero_pow hk])]
    simp
  have h : a ≠ a+x := by exact fun hh => hz (by linarith)
  obtain ⟨y,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) h
    Real.contDiff_cos.contDiffOn
  have hv : taylorWithinEval Real.cos n (uIcc a (a+x)) a (a+x) = localPoly a x (n+1) := by
    rw [taylor_within_apply,localPoly]
    refine sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
      Real.contDiff_cos.contDiffAt left_mem_uIcc,iter_cos,add_sub_cancel_left,smul_eq_mul]
    ring
  rw [hv,add_sub_cancel_left] at he
  rw [he,abs_div,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial (n+1)))]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one _ _))
    (Nat.cast_nonneg _)

theorem ratio_pi : |π - (R:ℝ) / Q| ≤ 1 / 10^18 := by
  norm_num [R,Q,abs_le]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

end PrimeGaps.Fourier.Cert
