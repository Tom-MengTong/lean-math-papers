import PrimeGaps07998.Corner

/-! Each integer beyond the lower hyperbola contributes at most one
extra multiple. The Λ mass of all such corners is controlled by log
factorials, with no pointwise divisor-function estimate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset
open scoped ArithmeticFunction

theorem high_one {U R : ℝ} (hu : 0 ≤ U) (h : U ≤ R+1) : 0 ≤ high U R ∧ high U R ≤ 1 := by
  have hs := (Nat.floor_le hu).trans_lt (h.trans_lt (add_lt_add_left (Nat.lt_floor_add_one R) 1))
  have he : ⌊U⌋₊ < ⌊R⌋₊+1+1 := by exact_mod_cast hs
  rw [high]
  constructor
  · exact sub_nonneg.mpr (Nat.cast_le.mpr (min_le_right _ _))
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show ⌊U⌋₊ ≤ 1 + min ⌊R⌋₊ ⌊U⌋₊ by omega)

theorem corner_le {Y Z R : ℝ} (hy : 0 ≤ Y) (hz : Y ≤ Z) (hr : 1 ≤ R)
    (hs : (Z-Y)*R ≤ Y) :
    |corner Y Z R| ≤ psiSum (Z/R) - psiSum (Y/R) := by
  have hp := zero_lt_one.trans_le hr
  have hn := Nat.floor_mono (div_le_div_of_nonneg_right hz hp.le)
  rw [corner,psiSum,psiSum,sub_step _ _ hn]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  have hv' : Y/R < v := (Nat.floor_lt (div_nonneg hy hp.le)).mp (mem_Ioc.mp hv).1
  have hv0 := (div_nonneg hy hp.le).trans_lt hv'
  have hv1 : Z/v ≤ R+1 := by
    rw [div_le_iff₀ hv0]
    linarith only [(div_lt_iff₀ hp).mp hv',hv',(le_div_iff₀ hp).mpr hs]
  obtain ⟨hl,hu⟩ := high_one (div_nonneg (hy.trans hz) hv0.le) hv1
  have hΛ : 0 ≤ Λ v := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_mul,abs_of_nonneg hΛ,abs_of_nonneg hl]
  exact mul_le_of_le_one_right hΛ hu

theorem psi_mono : Monotone psiSum := by
  intro Y Z h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h))
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem logCount {Y : ℝ} (hy : 0 ≤ Y) {N : ℕ} (hn : ⌊Y⌋₊ ≤ N) :
    (∑ B ∈ Icc 1 N, psiSum (Y/B)) = logSum ⌊Y⌋₊ := by
  rw [logSum_extended hy hn]
  have h : (∑ B ∈ Icc 1 N, psiSum (Y/B)) = part Y N := by simp [part]
  rw [h,part_extended hy hn,Nat.floor_natCast]
  refine sum_congr rfl fun B hB => ?_
  rw [min_eq_right (show ⌊Y/B⌋₊ ≤ N by
    rw [Nat.floor_div_natCast]
    exact (Nat.div_le_self _ _).trans hn)]

theorem sum_psi_diff {Y Z : ℝ} (hy : 0 ≤ Y) (hz : Y ≤ Z) (N : ℕ) :
    (∑ B ∈ Icc 1 N, (psiSum (Z/B) - psiSum (Y/B))) ≤ logSum ⌊Z⌋₊ - logSum ⌊Y⌋₊ := by
  have he : ⌊Z⌋₊ ≤ max N ⌊Z⌋₊ := le_max_right _ _
  rw [← logCount (hy.trans hz) he,← logCount hy ((Nat.floor_mono hz).trans he),← sum_sub_distrib]
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (le_max_left _ _)) ?_
  intro B hB _
  exact sub_nonneg.mpr (psi_mono (div_le_div_of_nonneg_right hz (Nat.cast_nonneg B)))

end PrimeGaps.Sharp
