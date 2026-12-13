import PrimeGaps07998.PrimeStair
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Rational enclosures used in the finite product estimate.
The positive series is stopped before k = 26. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Finset Real

theorem exp_eight : 2500 < exp 8 ∧ exp 8 < 2981 := by
  rw [show (8:ℝ) = (↑(8:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  constructor
  · exact lt_of_lt_of_le (by norm_num : (2500:ℝ) < 2.7182818283^8)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 8) (by norm_num)

theorem exp_fraction : (14.23:ℝ) < exp 2.656 := by
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 13)
  norm_num [sum_range_succ,Nat.factorial]

def part (k : ℕ) : ℝ := (8:ℝ)^k / k.factorial

def budget := ∑ k ∈ range 26, part k * (k:ℝ)

theorem part_nn (k : ℕ) : 0 ≤ part k := by unfold part;positivity

def total := ∑ k ∈ range 26, part k * (harmonic k:ℝ)

set_option maxHeartbeats 1800000 in
theorem total_bound : 2.6561 * 2981 < total := by
  norm_num [total,part,harmonic,sum_range_succ,Nat.factorial]

end PrimeGaps.Height
