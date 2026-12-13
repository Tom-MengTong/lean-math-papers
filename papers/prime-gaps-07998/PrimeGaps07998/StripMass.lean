import PrimeGaps07998.FirstMoment

/-! Uniform estimates for a strip (y,u], retaining the true bottom
cutoff and the point mass at log k = 0 in the prefix case. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset

variable {L y u : ℝ}

theorem range_mass (hl : 0 < L) (hy : 0 ≤ y) :
    |massSum (rangeV L y) L - y| ≤ 37/L :=
  abs_le.mpr ⟨(neg_nonpos.mpr (by positivity)).trans
    (sub_nonneg.mpr (mass_prefix_lower hl y)),sub_le_iff_le_add'.mpr (mass_prefix_upper hl hy)⟩

theorem strip_mass (hl : 0 < L) (hy : 0 ≤ y) (hu : y ≤ u) :
    |massSum (band L y u) L - (u-y)| ≤ 37/L := by
  have h1 : u-y-37/L ≤ massSum (band L y u) L := mass_band_lower hl hu hy
  have h2 : massSum (band L y u) L ≤ u-y+37/L := mass_band_upper hl hu (hy.trans hu)
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem strip_first (hL : 10^9 ≤ L) (hy : 0 ≤ y) (hu : y ≤ u) (hb : u ≤ b) :
    |firstMoment L (band L y u) - (u^2-y^2)/2| ≤ 74/L := by
  have hl : 0 < L := by linarith
  have he : firstMoment L (band L y u) = firstMoment L (rangeV L u) -
      firstMoment L (rangeV L y) := band_sum hl.le hu (fun k => mass L k * scale L k)
  rw [he,show (74:ℝ)/L=37/L + 37/L by ring]
  have h1 := abs_le.mp (range_first hL (hy.trans hu) hb)
  have h2 := abs_le.mp (range_first hL hy (hu.trans hb))
  exact abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩

theorem wide_ge (hy : 0 ≤ y) : y ≤ wide y := by unfold wide; linarith

theorem Esub (hl : 0 < L) (hy : y ≤ 17/100) : rangeE L y ⊆ rangeV L b := by
  intro k hk
  have h := (mem_band hl).mp hk
  exact mem_Icc.mpr ⟨h.1,(le_cutoff hl h.1).mpr (h.2.2.trans (wide_le_b hy))⟩

theorem Etilt (hL : 10^9 ≤ L) (hy : 0 ≤ y) (he : y ≤ 17/100) :
    (∫ x in y..wide y, 1-β+x) - 111/L ≤ ∑ k ∈ rangeE L y, mass L k * tilt L k := by
  have hl : 0 < L := by linarith
  have h1 := (abs_le.mp (strip_first hL hy (wide_ge hy) (wide_le_b he))).1
  have h2 := (abs_le.mp (strip_mass hl hy (wide_ge hy))).1
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num [β] : 0 ≤ 1-β)
  have h4 := mul_le_of_le_one_left (by positivity : 0 ≤ (37:ℝ)/L)
    (by norm_num [β] : 1-β ≤ 1)
  have eq : (∑ k ∈ rangeE L y, mass L k * tilt L k) =
      (1-β)*massSum (rangeE L y) L + firstMoment L (rangeE L y) := by
    rw [massSum,firstMoment,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by unfold tilt; ring
  rw [eq,intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,smul_eq_mul,
    integral_id,show (111:ℝ)/L = 37/L+74/L by ring]
  unfold rangeE
  linarith only [h1,h3,h4]

end PrimeGaps.Pair
