import PrimeGaps07998.Oriented
import PrimeGaps07998.GridSum

/-! Geometry of open-left closed-right cells after a logarithmic shift.
A point of contact has exactly zero length. -/
noncomputable section
namespace PrimeGaps.Mesh
open Pair Finset

def overlap (y z u v x : ℝ) := span (max y (u-x)) (min z (v-x))

variable {y z u v x : ℝ}

theorem overlap_pos : 0 < overlap y z u v x ↔ max y (u-x) < min z (v-x) := by
  rw [overlap,span,lt_max_iff,sub_pos]
  simp

theorem overlap_nonneg (y z u v x : ℝ) : 0 ≤ overlap y z u v x := le_max_right _ _

theorem overlap_le (hyz : y ≤ z) (u v x : ℝ) : overlap y z u v x ≤ z-y := by
  exact max_le (by linarith only [min_le_left z (v-x),le_max_left y (u-x)])
    (sub_nonneg.mpr hyz)

theorem hit_lower (h : 0 < overlap y z u v x) : y+x < v := by
  have hh := overlap_pos.mp h
  linarith only [hh,le_max_left y (u-x),min_le_right z (v-x)]

theorem hit_upper (h : 0 < overlap y z u v x) : u < z+x := by
  have hh := overlap_pos.mp h
  linarith only [hh,le_max_right y (u-x),min_le_left z (v-x)]

theorem overlap_zero (h : z+x ≤ u ∨ v ≤ y+x) : overlap y z u v x = 0 := by
  refine le_antisymm (le_of_not_gt fun hh => ?_) (overlap_nonneg _ _ _ _ _)
  exact h.elim (not_le.mpr (hit_upper hh)) (not_le.mpr (hit_lower hh))

theorem overlap_full (hyz : y ≤ z) (hl : u ≤ y+x) (hr : z+x ≤ v) :
    overlap y z u v x = z-y := by
  rw [overlap,span,max_eq_left (by linarith : u-x ≤ y),
    min_eq_left (by linarith : z ≤ v-x),max_eq_left (sub_nonneg.mpr hyz)]

theorem overlap_center (c y z u v x : ℝ) :
    overlap (c+y) (c+z) (c+u) (c+v) x = overlap y z u v x := by
  unfold overlap span
  rw [add_sub_assoc c v,add_sub_assoc c u,max_add_add_left,min_add_add_left,
    add_sub_add_left_eq_sub]

def clip (y z x : ℝ) := min z (max y x)

theorem overlap_clip (hyz : y ≤ z) (huv : u ≤ v) (x : ℝ) :
    overlap y z u v x = clip y z (v-x) - clip y z (u-x) := by
  unfold overlap span clip
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem overlap_split (hyz : y ≤ z) {m : ℝ} (hu : u ≤ m) (hv : m ≤ v) (x : ℝ) :
    overlap y z u m x + overlap y z m v x = overlap y z u v x := by
  rw [overlap_clip hyz hu,overlap_clip hyz hv,overlap_clip hyz (hu.trans hv)]
  ring

end PrimeGaps.Mesh
