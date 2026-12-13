import PrimeGaps07998.StripGrid

/-! Comparing the exact arithmetic strip against a linear test cut
off at an interior corner. No differentiability of the cap is needed. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair intervalIntegral

variable {L y t : ℝ}

theorem linear_mass (hL : 10^9 ≤ L) (hy : 0 ≤ y) {u : ℝ} (hu : y ≤ u) (hb : u ≤ b)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(∑ k ∈ band L y u, mass L k * (t - scale L k)) - (∫ x in y..u, t - x)| ≤ 111/L := by
  have hl : 0 < L := by linarith
  have he : (∑ k ∈ band L y u, mass L k * (t - scale L k)) =
      t * massSum (band L y u) L - firstMoment L (band L y u) := by
    rw [massSum,firstMoment,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h1 := (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (strip_mass hl hy hu)
  rw [← abs_of_nonneg ht,← abs_mul] at h1
  have hm := abs_le.mp h1
  have hf := abs_le.mp (strip_first hL hy hu hb)
  rw [he,integral_sub (continuous_const.intervalIntegrable _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const,smul_eq_mul,integral_id,show (111:ℝ)/L = 37/L + 74/L by ring]
  exact abs_le.mpr ⟨by linarith only [hm.1,hf.2],by linarith only [hm.2,hf.1]⟩

theorem clip_mass (hl : 0 < L) (y u t : ℝ) :
    (∑ k ∈ band L y u, mass L k * max (t - scale L k) 0) =
      ∑ k ∈ band L y (min u t), mass L k * (t - scale L k) := by
  have h : (band L y u).filter (fun k => scale L k ≤ t) = band L y (min u t) := by
    ext k
    simp only [mem_filter,mem_band hl,le_min_iff,and_assoc]
  rw [← h,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : scale L k ≤ t
  · rw [max_eq_left (sub_nonneg.mpr hk),ite_eq_left hk]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hk)),ite_eq_right hk,mul_zero]

theorem clip_integral {u : ℝ} (hu : y ≤ u) (ht : y ≤ t) :
    (∫ x in y..u, max (t - x) 0) = ∫ x in y..min u t, t - x := by
  have hc : Continuous (fun x : ℝ => max (t - x) 0) := by fun_prop
  have h1 : y ≤ min u t := le_min hu ht
  have h2 : min u t ≤ u := min_le_left _ _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable y (min u t))
    (hc.intervalIntegrable (min u t) u)]
  have h3 : (∫ x in min u t..u, max (t-x) 0) = 0 := by
    rcases le_total u t with h|h
    · rw [min_eq_left h,integral_same]
    rw [min_eq_right h]
    exact (integral_congr (g := fun _ => (0:ℝ)) fun x hx =>
      max_eq_right (sub_nonpos.mpr (show t ≤ x by rw [Set.uIcc_of_le h] at hx; exact hx.1))).trans
      (by simp)
  rw [h3,add_zero]
  refine integral_congr fun x hx => max_eq_left (sub_nonneg.mpr ?_)
  rw [Set.uIcc_of_le h1] at hx
  exact hx.2.trans (min_le_right _ _)

theorem cap_mass (hL : 10^9 ≤ L) (hy : 0 ≤ y) (ht : y ≤ 17/100) :
    |(∑ k ∈ rangeE L y, mass L k * max (17/100 - scale L k) 0) -
      (∫ x in y..wide y, max (17/100 - x) 0)| ≤ 111/L := by
  rw [rangeE,clip_mass (by linarith : 0 < L),clip_integral (wide_ge hy) ht]
  exact linear_mass hL hy (le_min (wide_ge hy) ht)
    ((min_le_left _ _).trans (wide_le_b ht)) (by norm_num) (by norm_num)

end PrimeGaps.Mesh
