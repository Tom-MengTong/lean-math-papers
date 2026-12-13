import PrimeGaps07998.ArrivalBounds
import PrimeGaps07998.StripMass
import PrimeGaps07998.GridSum

/-! The signed V-W contribution telescopes on its original discrete
measure. This uses no regularity of W in the external parameter L. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical Mesh

def potW (K : ℕ) (L t : ℝ) :=
  -∑ k ∈ ids K, mass L k * span (scale L k) t * incoming K L (shellSet K L) k

variable {L y z : ℝ} {K k : ℕ}

theorem potW_zero (hl : 0 < L) (K : ℕ) : potW K L 0 = 0 := by
  rw [potW]
  suffices (∑ k ∈ ids K, mass L k * span (scale L k) 0 * incoming K L (shellSet K L) k) = 0 by
    rw [this,neg_zero]
  refine sum_eq_zero fun k _ => ?_
  have h : 0 ≤ scale L k := div_nonneg (Real.log_natCast_nonneg _) hl.le
  rw [span,max_eq_right (sub_nonpos.mpr h),mul_zero,zero_mul]

theorem potW_end (K : ℕ) (L : ℝ) : potW K L b = mixedVW K L := by
  rw [potW,mixedVW,oneStep,sum_filter,sum_product]
  refine congrArg Neg.neg (sum_congr rfl fun k _ => ?_)
  by_cases h : scale L k ≤ b
  · rw [span,max_eq_left (sub_nonneg.mpr h)]
    simp only [incoming,arrivals,low,base,sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [hp,h,mul_ite]
  · simp [h,span,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

theorem inc_nonneg (hl : 0 < L) (K k : ℕ) (S : Finset ℕ) : 0 ≤ incoming K L S k :=
  sum_nonneg fun _ hp => prime_nonneg hl.le (base_primes _ _ (mem_filter.mp hp).1)

theorem potW_diff (hl : 0 < L) (hyz : y ≤ z) (hz : z ≤ b) :
    let K := cutoff L H
    potW K L z - potW K L y ≤
      ∑ k ∈ rangeV L y, mass L k * response K L y z (shellSet K L) k := by
  intro K
  let S := shellSet K L
  have ht : rangeV L y ⊆ ids K := range_sub hl (hyz.trans hz)
  rw [potW,potW,neg_sub_neg,← sum_sub_distrib,← sum_on_mask ht]
  refine sum_le_sum fun k hk => ?_
  by_cases h : k ∈ rangeV L y
  · have hu := rangeV_scale hl h
    have hq : k ∉ shellSet K L := fun hm =>
      not_le.mpr (mem_filter.mp hm).2.1 (hu.trans (hyz.trans (hz.trans (by norm_num [β,b,c]))))
    rw [response,loss_all hu,span,span,max_eq_left (sub_nonneg.mpr hu),
      max_eq_left (sub_nonneg.mpr (hu.trans hyz))]
    simp only [flag,h,hq,ite_false,ite_true]
    exact le_of_eq (by ring)
  · simp only [flag,h,ite_false,mul_zero,sub_nonpos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith : y-scale L k ≤ z-scale L k) le_rfl)
        (mass_nonneg hl.le k)) (inc_nonneg hl K k S)

theorem VW {J : ℕ} (hL : 10^9 ≤ L) (hJ : 0 < J) :
    mixedVW (cutoff L H) L ≤ rowPair L J Columns.V Columns.W + 3 * bill J L 0 2644 := by
  let K := cutoff L H
  have hl : 0 < L := by linarith
  have he : potW K L b - potW K L 0 ≤ cost (cutoff L β) L (whole (shellSet K L) L)
      (columnV L J) + 3 * bill J L 0 2644 := by
    refine emitV hJ le_rfl fun y z hy hyz hz => ?_
    have h := (abs_le.mp (B_mask (by linarith : 100 ≤ L) hy hyz hz (Wsub K L)
      (range_sub hl (hyz.trans hz)))).1
    rw [zero_mul,add_zero]
    exact (potW_diff hl hyz hz).trans (by linarith only [h])
  rw [potW_zero hl,potW_end,sub_zero,cost.symm] at he
  exact he

end PrimeGaps.Pair
