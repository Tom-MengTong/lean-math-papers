import PrimeGaps07998.Masks

/-! The full A and W diagonal entries. The prime allowed to enter W
retains its original factor cutoff. Dropping that cutoff is only used
in an upper bound with nonnegative weights. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset

variable {L : ℝ} {K k p : ℕ} {S : Finset ℕ}

theorem Asub (hl : 0 < L) : rangeV L b ⊆ ids (cutoff L H) :=
  Icc_subset_Icc_right (cutoff_mono hl.le (by norm_num [H,b,β,c]))

theorem Wsub (K : ℕ) (L : ℝ) : shellSet K L ⊆ ids K := filter_subset _ _

theorem rangeV_scale {x : ℝ} (hl : 0 < L) (hk : k ∈ rangeV L x) : scale L k ≤ x :=
  (le_cutoff hl (mem_Icc.mp hk).1).mp (mem_Icc.mp hk).2

theorem arrival_scale (h : p ∈ arrivals K S k) (hk : 0 < k) :
    scale L (k*p) = scale L k + scale L p :=
  scale_mul L hk (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1

def polyA (x : ℝ) := (1 - β + x) * (β - x + 2*b - 2*x)

theorem polyA_mono : MonotoneOn polyA (Set.Icc 0 b) := by
  intro x hx y hy hxy
  have h : 0 ≤ β + 2*b - 3*(1-β) - 3*(x+y) := by
    linarith only [hx.2,hy.2,show 0 ≤ β+2*b-3*(1-β)-6*b by norm_num [β,b,c]]
  unfold polyA
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) h]

theorem AA (hL : 10^9 ≤ L) :
    cost (cutoff L β) L (whole (rangeV L b) L) (whole (rangeV L b) L) ≤
      (∫ u in (0:ℝ)..b, polyA u) + (errQ L + 121/L) := by
  have hl : 0 < L := by linarith
  have he := (abs_le.mp (mask_cost (by linarith : 100 ≤ L) (Asub hl) (Asub hl))).2
  have hi := diag_mask_bound hL (Asub hl) (F := fun k => b - scale L k) fun k hk => by
    apply incoming_upper hl (sub_nonneg.mpr (rangeV_scale hl hk))
    intro p hp
    have h := rangeV_scale hl (mem_filter.mp hp).2.2
    rw [arrival_scale hp (mem_Icc.mp hk).1] at h
    linarith
  have hq := quadrature hl (by norm_num [b,β,c] : 0 ≤ b)
    (by unfold polyA; fun_prop) polyA_mono (by norm_num [polyA,b,β,c])
  have heq : (∑ k ∈ rangeV L b, mass L k * tilt L k *
      (β - scale L k + 2 * (b - scale L k))) =
      ∑ k ∈ ids (cutoff L b), mass L k * polyA (scale L k) :=
    sum_congr rfl fun _ _ => by unfold tilt polyA; ring
  rw [heq] at hi
  have hu := mul_le_of_le_one_left (show 0 ≤ (37:ℝ)/L by positivity)
    (show polyA b ≤ 1 by norm_num [polyA,b,β,c])
  rw [show (121:ℝ)/L = 84/L + 37/L by ring]
  linarith only [he,hi,hq,hu]

theorem WW (hL : 10^9 ≤ L) :
    let K := cutoff L H
    cost (cutoff L β) L (whole (shellSet K L) L) (whole (shellSet K L) L) ≤
      rawWW K L + (errQ L + 84/L) := by
  intro K
  have hl : 0 < L := by linarith
  have he := (abs_le.mp (mask_cost (by linarith : 100 ≤ L) (Wsub K L) (Wsub K L))).2
  have hi := diag_mask_bound hL (Wsub K L) (F := fun _ => δ) fun k hk => by
    apply incoming_upper hl (by norm_num [δ,H])
    intro p hp
    have h := (mem_filter.mp (mem_filter.mp hp).2.2).2.2.1
    rw [arrival_scale hp (mem_Icc.mp (Wsub K L hk)).1] at h
    unfold δ
    linarith only [h,(mem_filter.mp hk).2.1]
  change _ ≤ rawWW K L + 84/L at hi
  change _ - qMain (cutoff L H) L β _ _ ≤ _ at he
  dsimp [K] at *
  linarith only [he,hi]

end PrimeGaps.Pair
