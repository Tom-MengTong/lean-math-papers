import QHarmonic
import QWave

/-! Split a real arithmetic progression by its nearest integer. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section

lemma nat_sep {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i:ℝ)-j| := by
  rcases lt_or_gt_of_ne h with e|e
  · rw [abs_sub_comm]
    exact (le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+i ≤ j by omega))).trans (le_abs_self _)
  · exact (le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+j ≤ i by omega))).trans (le_abs_self _)

lemma round_block {α : ℝ} (N : ℕ) (j : ℤ) :
    Apart ((range N).filter fun h : ℕ => round (α*h) = j) (fun h : ℕ => remZ (α*(h:ℝ))) |α| := by
  intro x hx y hy hn
  simp only [remZ,(mem_filter.mp hx).2,(mem_filter.mp hy).2,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (nat_sep hn)

theorem round_sum {α U : ℝ} {N : ℕ} {w : ℕ → ℝ} (ha : α ≠ 0) (hu : 0 ≤ U)
    (hw : ∀ h ∈ range N, 0 ≤ w h ∧ w h ≤ U ∧ w h * |remZ (α*(h:ℝ))| ≤ 1) :
    ∑ h ∈ range N, w h ≤ (2*|α| *N+3) * (2*U + 2*(1/|α|)*har N) := by
  let t := ⌊|α| *N+1⌋
  have ht : 0 ≤ t := Int.floor_nonneg.mpr (by positivity)
  have hc : ((Icc (-t) t).card:ℝ) ≤ 2*|α| *N+3 := by
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [show (t:ℝ) ≤ |α| *N+1 from Int.floor_le _]
  have hm : ∀ h ∈ range N, round (α*(h:ℝ)) ∈ Icc (-t) t := by
    intro h hh
    rw [mem_Icc,← abs_le]
    apply Int.le_floor.mpr
    have hb : (h:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hh).le
    rw [Int.cast_abs]
    refine (abs_le.mpr ?_)
    have h1 := abs_le.mp (abs_sub_round (α*(h:ℝ)))
    have h2 := abs_le.mp (show |α*(h:ℝ)| ≤ |α| *N by
      rw [abs_mul,Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    constructor <;> linarith
  rw [← sum_fiberwise_of_maps_to (g:=fun h : ℕ => round (α*(h:ℝ))) hm]
  have hh := har_pos N
  refine (sum_le_sum (g:=fun _ => 2*U + 2*(1/|α|)*har N) ?_).trans ?_
  · intro j _
    exact (round_block N j).bound (abs_pos.mpr ha) hu zero_le_one
      ((card_filter_le _ _).trans_eq (card_range _)) (fun h e => hw h (mem_filter.mp e).1)
  · rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity)

#print axioms round_sum
end
end FourSelmer.Arc
