import PrimeGaps07998.Hyperbola

/-! The strict corner of the hyperbola, including simultaneous jumps. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset
open scoped ArithmeticFunction

def high (U R : ℝ) := (⌊U⌋₊:ℝ) - (min ⌊R⌋₊ ⌊U⌋₊:ℕ)

def corner (Y Z R : ℝ) :=
  ∑ v ∈ Ioc ⌊Y/R⌋₊ ⌊Z/R⌋₊, Λ v * high (Z/v) R

def cutHits (Y Z R : ℝ) :=
  ∑ v ∈ Icc 1 ⌊Y/R⌋₊, Λ v * hits (Y/v) (Z/v)

theorem high_count {Y R : ℝ} (hy : 0 ≤ Y) (hr : 1 ≤ R) :
    logSum ⌊Y⌋₊ - part Y R = ∑ v ∈ Icc 1 ⌊Y/R⌋₊, Λ v * high (Y/v) R := by
  have hp := zero_lt_one.trans_le hr
  have hn := Nat.floor_mono (div_le_self hy hr)
  rw [logSum_extended hy le_rfl,part_extended hy le_rfl,← sum_sub_distrib]
  simp only [high,mul_sub]
  symm
  refine sum_subset (Icc_subset_Icc_right hn) fun v hv hv' => ?_
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast (mem_Icc.mp hv).1
  have h : Y/v ≤ R := by
    rw [div_le_iff₀ hv0,mul_comm,← div_le_iff₀ hp]
    exact le_of_not_ge fun hl => hv' (mem_Icc.mpr ⟨(mem_Icc.mp hv).1,Nat.le_floor hl⟩)
  rw [min_eq_right (Nat.floor_mono h),sub_self]

theorem cut_identity {Y Z R : ℝ} (hy : 0 ≤ Y) (hz : Y ≤ Z) (hr : 1 ≤ R) :
    (logSum ⌊Z⌋₊ - logSum ⌊Y⌋₊) - (part Z R - part Y R) =
      cutHits Y Z R + corner Y Z R := by
  have hp := zero_lt_one.trans_le hr
  have hn := Nat.floor_mono (div_le_div_of_nonneg_right hz hp.le)
  rw [sub_sub_sub_comm,high_count (hy.trans hz) hr,high_count hy hr,corner,← sub_step _ _ hn]
  have h (v : ℕ) (hv : v ∈ Icc 1 ⌊Y/R⌋₊) :
      Λ v * high (Z/v) R - Λ v * high (Y/v) R = Λ v * hits (Y/v) (Z/v) := by
    have hv0 : 0 < (v:ℝ) := by exact_mod_cast (mem_Icc.mp hv).1
    have he : R ≤ Y/v := by
      rw [le_div_iff₀ hv0,mul_comm,← le_div_iff₀ hp]
      exact (Nat.le_floor_iff (div_nonneg hy hp.le)).mp (mem_Icc.mp hv).2
    have he' := he.trans (div_le_div_of_nonneg_right hz hv0.le)
    rw [high,high,min_eq_left (Nat.floor_mono he'),min_eq_left (Nat.floor_mono he),hits]
    ring
  have hh := sum_congr rfl h
  rw [sum_sub_distrib] at hh
  unfold cutHits
  linarith

end PrimeGaps.Sharp
