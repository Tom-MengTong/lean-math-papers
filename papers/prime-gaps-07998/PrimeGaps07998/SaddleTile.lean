import PrimeGaps07998.SaddlePhase

/-! The fractional parts at internal ends occur as one difference
and one controlled increment of the common quadratic phase. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Osc Finset Real

def excess (Q s r : ℝ) (k : ℤ) := grid Q s r k - pos Q s r k
def boundary (Q s r l : ℝ) (k : ℤ) : ℂ := (excess Q s r k:ℂ) * model Q s l k

theorem excess_bound (Q s r : ℝ) (k : ℤ) : ‖(excess Q s r k:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,excess,pos,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (grid Q s r k)]

theorem model_bound (Q s l : ℝ) (k : ℤ) : ‖model Q s l k‖ ≤ 1 := by
  rw [model,norm_mul,norm_mul,norm_e,norm_e,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
  exact tent_le _ _

theorem boundary_bound (Q s r l : ℝ) (k : ℤ) : ‖boundary Q s r l k‖ ≤ 1 := by
  rw [boundary,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (excess_bound _ _ _ _)).trans (model_bound _ _ _ _)

namespace Centre
variable {A Q s r X : ℝ} {k : ℤ} (h : Centre A Q s r)
include h

theorem rounded (l : ℕ) (hl : 1 ≤ (l:ℝ)) (hk : k ∈ band A) :
    ‖((tile Q s r k).card:ℂ) * model Q s l k - r * model Q s l k -
      (boundary Q s r l k - boundary Q s r l (k+1))‖ ≤ 26*l/A := by
  have hm : ‖model Q s l (k+1) - model Q s l k‖ ≤ 24*l/A := by
    unfold model
    rw [← mul_sub,norm_mul,norm_mul,norm_e,mul_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h.wave_step (Nat.cast_nonneg l) hk)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
    exact tent_le _ _
  have hc : ((tile Q s r k).card:ℂ) = ↑(pos Q s r (k+1)) - ↑(pos Q s r k) := by
    simpa using congrArg Complex.ofReal (h.tile_size hk)
  have he : ((tile Q s r k).card:ℂ) * model Q s l k - r * model Q s l k -
      (boundary Q s r l k - boundary Q s r l (k+1)) =
      (↑(grid Q s r ↑(k+1)-grid Q s r k-r):ℂ)*model Q s l k +
      (excess Q s r (k+1):ℂ)*(model Q s l (k+1)-model Q s l k) := by
    rw [hc];unfold boundary excess; push_cast;ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (model_bound _ _ _ _)).trans
      (h.grid_step hk)) ((mul_le_of_le_one_left (norm_nonneg _) (excess_bound _ _ _ _)).trans hm)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) h.ap.le

theorem tile_error (l : ℕ) (hl : 1 ≤ (l:ℝ)) (hX : X = (l:ℝ)*s^2) (hk : k ∈ band A) :
    ‖(∑ q ∈ tile Q s r k, value Q X q) - r * model Q s l k -
      (boundary Q s r l k - boundary Q s r l (k+1))‖ ≤ 6500*l/A := by
  have hh : ‖(∑ q ∈ tile Q s r k, value Q X q) - ((tile Q s r k).card:ℂ)*model Q s l k‖ ≤
      4 * (1604*l/A) := by
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun q hq => h.approx_value l hl hX hk hq).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have := h.ap
    exact mul_le_mul_of_nonneg_right (h.tile_count hk) (by positivity)
  have ha := norm_add_le _ _ |>.trans (add_le_add hh (h.rounded l hl hk))
  convert ha.trans (show 4 * (1604*l/A) + 26*l/A ≤ 6500*l/A by
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) h.ap.le) using 2
  ring

end Centre
end PrimeGaps.Saddle
