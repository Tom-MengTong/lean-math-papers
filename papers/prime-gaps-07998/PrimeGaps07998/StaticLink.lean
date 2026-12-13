import PrimeGaps07998.StaticDiagonal

/-! The A-W coefficient on the true ordered links, with the shell
restriction tested on kp and the lower weight evaluated at k. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

variable {L : ℝ} {K k : ℕ}

theorem no_return (hl : 0 < L) (hk : b < scale L k) :
    incoming K L (rangeV L b) k = 0 := by
  have he : arrivals K (rangeV L b) k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have hs := rangeV_scale hl (mem_filter.mp hp).2.2
    have hpk := (mem_Icc.mp (mem_filter.mp hp).2.2).1
    have hk' : 0 < k := Nat.pos_of_mul_pos_right hpk
    rw [arrival_scale hp hk'] at hs
    have hn : 0 ≤ scale L p := div_nonneg (Real.log_natCast_nonneg _) hl.le
    linarith
  rw [incoming,he,sum_empty]

theorem AW_row (hl : 0 < L) (hk : k ∈ ids (cutoff L H)) :
    let K := cutoff L H
    row K L β (flag (rangeV L b)) (flag (shellSet K L)) k =
      if scale L k ≤ b then incoming K L (shellSet K L) k else 0 := by
  intro K
  rw [flag_row (Asub hl) (Wsub K L)]
  have ha : k ∈ rangeV L b ↔ scale L k ≤ b := by
    simp only [rangeV,mem_Icc,(mem_Icc.mp hk).1,true_and,le_cutoff hl (mem_Icc.mp hk).1]
  by_cases hs : scale L k ≤ b
  · have hw : k ∉ shellSet K L := by
      intro hw
      exact not_le.mpr (mem_filter.mp hw).2.1 (hs.trans (by norm_num [b,β,c]))
    simp [flag,ha,hs,hw]
    rfl
  · simp [flag,ha,hs,no_return hl (lt_of_not_ge hs)]

theorem AW_main (hl : 0 < L) :
    let K := cutoff L H
    qMain K L β (flag (rangeV L b)) (flag (shellSet K L)) = mixedAW K L := by
  intro K
  rw [qMain,mixedAW,oneStep,sum_filter,sum_product]
  refine sum_congr rfl fun k hk => ?_
  rw [AW_row hl hk]
  by_cases hs : scale L k ≤ b
  · simp only [hs,ite_true,incoming,arrivals,low,base,sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [hp,mul_ite]
    rfl
  · simp [hs]

theorem AW (hL : 100 ≤ L) :
    let K := cutoff L H
    |cost (cutoff L β) L (whole (rangeV L b) L) (whole (shellSet K L) L) -
      mixedAW K L| ≤ errQ L := by
  have hl : 0 < L := by linarith
  intro K
  rw [← AW_main hl]
  exact mask_cost hL (Asub hl) (Wsub K L)

end PrimeGaps.Pair
