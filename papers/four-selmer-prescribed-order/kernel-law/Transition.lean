import LawTV
import RankTail

open Finset
namespace FourSelmer.Flip

/-- Direct finite-size comparison for bounded real tests. No infinite product needed. -/
theorem bounded_test {r s N : ℕ} (hr : r ≤ s) (hp : r%2 = s%2) (hN : s < N)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| ≤ 1) :
    |(∑ j ∈ range N, (law r j : ℝ)*u j) - ∑ j ∈ range N, (law s j : ℝ)*u j| ≤
       4/3*((2:ℝ)⁻¹^r - (2:ℝ)⁻¹^s) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ j ∈ range N, |(law r j : ℝ) - (law s j : ℝ)|)
  · refine sum_le_sum fun j _ => ?_
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu j)
  · have h := (Rat.cast_le (K := ℝ)).mpr (same_parity r s N hr hp hN)
    push_cast at h
    have e (i : ℕ) : (((2:ℚ)⁻¹ ^ i : ℚ) : ℝ) = (2:ℝ)⁻¹ ^ i := by
      change (Rat.castHom ℝ) _ = _
      rw [map_pow]; norm_num
    rwa [e r, e s] at h

#print axioms bounded_test
#print axioms FourSelmer.GreedyRank.quarter
end FourSelmer.Flip
