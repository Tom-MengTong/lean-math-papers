import PrimeGaps07998.MovingInput

/-! A two-sided first moment of the actual arithmetic mass. The lower
bound follows by counting ordered pairs up to the later of their indices.
The atom on the diagonal can only help the inequality. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset

variable {L y : ℝ}

theorem first_lower_aux (hl : 0 < L) (n : ℕ) :
    (massSum (ids n) L)^2 / 2 ≤ firstMoment L (ids n) + 37/L * massSum (ids n) L := by
  induction n with
  | zero => simp [massSum,firstMoment,ids]
  | succ k ih =>
    have hm := mass_nonneg hl.le (k+1)
    have h0 : 0 ≤ scale L (k+1) := div_nonneg (Real.log_natCast_nonneg _) hl.le
    have he : massSum (ids (k+1)) L ≤ scale L (k+1) + 37/L :=
      (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right ((le_cutoff hl (Nat.succ_pos k)).mpr le_rfl))
        (fun n _ _ => mass_nonneg hl.le n)).trans (mass_prefix_upper hl h0)
    have ha : massSum (ids (k+1)) L = massSum (ids k) L + mass L (k+1) :=
      sum_Icc_succ_top (by omega) _
    have hb : firstMoment L (ids (k+1)) = firstMoment L (ids k) +
        mass L (k+1)*scale L (k+1) := sum_Icc_succ_top (by omega) _
    rw [ha] at he
    rw [ha,hb]
    nlinarith only [ih,mul_le_mul_of_nonneg_left he hm,sq_nonneg (mass L (k+1))]

theorem range_sub (hl : 0 < L) (hy : y ≤ b) : rangeV L y ⊆ ids (cutoff L H) :=
  (Icc_subset_Icc_right (cutoff_mono hl.le hy)).trans (Asub hl)

theorem range_first (hL : 10^9 ≤ L) (hy : 0 ≤ y) (hb : y ≤ b) :
    |firstMoment L (rangeV L y) - y^2/2| ≤ 37/L := by
  have hl : 0 < L := by linarith
  have hu := massSum_le_one hL (range_sub hl hb)
  have hd : y ≤ massSum (rangeV L y) L := mass_prefix_lower hl y
  have h1 : (∫ x in (0:ℝ)..y, x) = y^2/2 := by
    rw [integral_id]
    ring
  have h2 := quadrature hl hy (F := fun x => x) continuous_id (monotone_id.monotoneOn _) hy
  rw [h1] at h2
  have h3 := first_lower_aux hl (cutoff L y)
  change massSum (rangeV L y) L ^ 2 / 2 ≤
    firstMoment L (rangeV L y) + 37/L * massSum (rangeV L y) L at h3
  change firstMoment L (rangeV L y) ≤ y^2/2 + y*(37/L) at h2
  have h4 := mul_le_of_le_one_right (by positivity : 0 ≤ (37:ℝ)/L) hu
  have h5 := mul_le_of_le_one_left (by positivity : 0 ≤ (37:ℝ)/L) (hd.trans hu)
  exact abs_le.mpr ⟨by linarith only [h3,h4,pow_le_pow_left₀ hy hd 2],
    by linarith only [h2,h5]⟩

end PrimeGaps.Pair
