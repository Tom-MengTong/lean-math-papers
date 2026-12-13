import PrimeGaps07998.Mertens

/-! Two exact counts of the same positive lattice points. Bounds on
either coordinate may be nonintegral. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset
open scoped ArithmeticFunction

def psiSum (x : ℝ) := ∑ v ∈ Icc 1 ⌊x⌋₊, Λ v
def part (Y R : ℝ) := ∑ r ∈ Icc 1 ⌊R⌋₊, psiSum (Y/r)
def hits (Y Z : ℝ) := (⌊Z⌋₊:ℝ) - ⌊Y⌋₊

theorem sub_step (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 b, f n) - ∑ n ∈ Icc 1 a, f n = ∑ n ∈ Ioc a b, f n := by
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc_right hab)]
  have e : Icc 1 b \ Icc 1 a = Ioc a b := by
    ext n
    simp only [mem_sdiff,mem_Icc,mem_Ioc]
    omega
  rw [e]

theorem hits_nonneg {Y Z : ℝ} (h : Y ≤ Z) : 0 ≤ hits Y Z :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Nat.floor_mono h))

theorem hits_le {Y Z : ℝ} (hz : 0 ≤ Z) : hits Y Z ≤ Z-Y+1 := by
  unfold hits
  linarith [Nat.lt_floor_add_one Y,Nat.floor_le hz]

theorem floordiv_zero {Y : ℝ} (_hy : 0 ≤ Y) {v : ℕ} (hv : ⌊Y⌋₊ < v) :
    ⌊Y/v⌋₊ = 0 := by
  rw [Nat.floor_div_natCast]
  exact Nat.div_eq_of_lt hv

theorem logSum_extended {Y : ℝ} (_hy : 0 ≤ Y) {N : ℕ} (hn : ⌊Y⌋₊ ≤ N) :
    logSum ⌊Y⌋₊ = ∑ v ∈ Icc 1 N, Λ v * (⌊Y/v⌋₊:ℝ) := by
  rw [logSum_eq]
  simp only [Nat.floor_div_natCast]
  refine sum_subset (Icc_subset_Icc_right hn) fun v hv hv' => ?_
  have hl := (mem_Icc.mp hv).1
  have hu : ⌊Y⌋₊ < v := not_le.mp fun h => hv' (mem_Icc.mpr ⟨hl,h⟩)
  rw [Nat.div_eq_of_lt hu,Nat.cast_zero,mul_zero]

theorem part_extended {Y : ℝ} (_hy : 0 ≤ Y) {N : ℕ} (hn : ⌊Y⌋₊ ≤ N) (R : ℝ) :
    part Y R = ∑ v ∈ Icc 1 N, Λ v * (min ⌊R⌋₊ ⌊Y/v⌋₊ : ℕ) := by
  have hp (r : ℕ) (hr : r ∈ Icc 1 ⌊R⌋₊) :
      psiSum (Y/r) = ∑ v ∈ Icc 1 N, if r ≤ ⌊Y/v⌋₊ then Λ v else 0 := by
    have hr' : 0 < r := (mem_Icc.mp hr).1
    have hl : ⌊Y/r⌋₊ ≤ N := by
      rw [Nat.floor_div_natCast]
      exact (Nat.div_le_self _ _).trans hn
    have he : (Icc 1 N).filter (fun v : ℕ => r ≤ ⌊Y/v⌋₊) = Icc 1 ⌊Y/r⌋₊ := by
      ext v
      rw [mem_filter,mem_Icc,mem_Icc]
      by_cases hv : 0 < v
      · have ht : r ≤ ⌊Y/v⌋₊ ↔ v ≤ ⌊Y/r⌋₊ := by
          rw [Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.le_div_iff_mul_le hv,
            Nat.le_div_iff_mul_le hr',mul_comm]
        rw [ht]
        omega
      · omega
    rw [← sum_filter,he,psiSum]
  rw [part,sum_congr rfl hp,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have e : (Icc 1 ⌊R⌋₊).filter (fun r => r ≤ ⌊Y/v⌋₊) = Icc 1 (min ⌊R⌋₊ ⌊Y/v⌋₊) := by
    ext r
    simp [and_assoc]
  rw [← sum_filter,e,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]

end PrimeGaps.Sharp
