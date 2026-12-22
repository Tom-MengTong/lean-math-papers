import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import BinomRatio

/-! A two-sided deviation estimate for a fair binomial variable in the
normalization of the paper. -/
open Finset Real FourSelmer.Signs
noncomputable section
namespace FourSelmer.Central

lemma moment (n : ℕ) (z : ℝ) :
    ∑ k ∈ range (n+1), prob n k * exp (z*((k:ℝ)-n/2)) = (cosh (z/2))^n := by
  rw [cosh_eq,div_pow,add_pow,Finset.sum_div]
  refine sum_congr rfl (fun k hk => ?_)
  have e : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,Nat.cast_sub e,
    show (k:ℝ)*(z/2) + ((n:ℝ)-k)*(-(z/2)) = z*(k-n/2) by ring,prob]
  ring

lemma moment_le (n : ℕ) (z : ℝ) :
    ∑ k ∈ range (n+1), prob n k * exp (z*((k:ℝ)-n/2)) ≤ exp (n*z^2/8) := by
  rw [moment]
  refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) n).trans_eq ?_
  rw [←exp_nat_mul];congr 1;ring

lemma one_tail (n : ℕ) (z a : ℝ) :
    (∑ k ∈ range (n+1), if a ≤ z*((k:ℝ)-n/2) then prob n k else 0)
      ≤ exp (n*z^2/8-a) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans (sum_le_sum fun k _ => ?_) (moment_le n z)
  split
  next h => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (prob_nonneg _ _)
  next => rw [zero_mul];exact mul_nonneg (prob_nonneg _ _) (exp_pos _).le

lemma two_tail (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    (∑ k ∈ range (n+1), if w ≤ |(k:ℝ)-n/2| then prob n k else 0)
      ≤ 2 * exp (n*z^2/8-z*w) := by
  have b := add_le_add (one_tail n z (z*w)) (one_tail n (-z) (z*w))
  rw [neg_sq,←two_mul,←sum_add_distrib] at b
  refine le_trans (sum_le_sum fun k _ => ?_) b
  have nn := prob_nonneg n k
  split
  next hh =>
    have := mul_le_mul_of_nonneg_left hh hz
    rw [←abs_of_nonneg hz,←abs_mul,abs_of_nonneg hz] at this
    rcases le_abs.mp this with h|h
    · rw [ite_eq_left h]
      split <;> linarith
    · rw [←neg_mul] at h
      rw [ite_eq_left h]
      split <;> linarith
  next => split <;> split <;> linarith

#print axioms moment_le
#print axioms two_tail
end FourSelmer.Central
