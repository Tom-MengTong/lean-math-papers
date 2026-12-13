import PrimeGaps07998.Mass
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Explicit bounds for the unshifted sum and for Δ including Euler’s constant in (1a).
These are finite inequalities, uniform even at a jump. -/
noncomputable section
open Finset
open scoped ArithmeticFunction

namespace PrimeGaps

def logSum (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Real.log n
def mangoldtSum (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n / n
def remainder (y : ℝ) : ℝ := mangoldtSum ⌊y⌋₊ - Real.log y

theorem logSum_eq (N : ℕ) :
    logSum N = ∑ q ∈ Icc 1 N, Λ q * (↑(N / q : ℕ) : ℝ) := by
  have he : ∀ n ∈ Icc 1 N, Real.log n =
      ∑ q ∈ Icc 1 N, if q ∣ n then Λ q else 0 := by
    intro n hn
    have hu : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1
    have eq : (Icc 1 N).filter (· ∣ n) = n.divisors := by
      ext q
      rw [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hu⟩, fun h =>
        ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h.1).trans (mem_Icc.mp hn).2⟩, h.1⟩⟩
    rw [← sum_filter, eq, ArithmeticFunction.vonMangoldt_sum]
  rw [logSum, sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter, sum_multiples_div (mem_Icc.mp hq).1]
  simp [Nat.card_Icc, mul_comm]

theorem logSum_bounds {N : ℕ} (hN : 1 ≤ N) :
    N * (Real.log N - 1) ≤ logSum N ∧ logSum N ≤ N * Real.log N := by
  constructor
  · induction N, hN using Nat.le_induction with
    | base => norm_num [logSum]
    | succ n hn ih =>
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
      rw [Real.log_div (by positivity) hn'.ne', le_sub_iff_add_le, le_div_iff₀ hn'] at h
      unfold logSum at *
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.cast_add, Nat.cast_one]
      linarith
  · calc
      logSum N ≤ ∑ _ ∈ Icc 1 N, Real.log N := by
        refine sum_le_sum fun n hn => Real.log_le_log ?_ ?_
        · exact_mod_cast (mem_Icc.mp hn).1
        · exact_mod_cast (mem_Icc.mp hn).2
      _ = _ := by simp [Nat.card_Icc]

theorem mangoldtSum_tight {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ mangoldtSum N ∧ mangoldtSum N ≤ Real.log N + 6 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hl, hu⟩ := logSum_bounds hN
  have expand : N * mangoldtSum N = ∑ n ∈ Icc 1 N, Λ n * (N / (n : ℝ)) := by
    rw [mangoldtSum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have psi : ∑ n ∈ Icc 1 N, Λ n ≤ 6 * (N : ℝ) := by
    have ht := Chebyshev.psi_le_const_mul_self hn.le
    rw [Chebyshev.psi, Nat.floor_natCast, show Ioc 0 N = Icc 1 N by
      ext i; simp only [mem_Ioc, mem_Icc]; omega] at ht
    apply ht.trans
    apply mul_le_mul_of_nonneg_right _ hn.le
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [logSum_eq] at hl hu
  constructor
  · apply (mul_le_mul_iff_right₀ hn).mp
    rw [expand]
    exact hl.trans (sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg)
  · apply (mul_le_mul_iff_right₀ hn).mp
    rw [expand, mul_add, mul_comm (N : ℝ) 6]
    refine le_trans ?_ (add_le_add hu psi)
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hq' : 0 < q := (mem_Icc.mp hq).1
    have hb : (N : ℝ) / q ≤ ↑(N / q : ℕ) + 1 := by
      apply (div_le_iff₀ (by exact_mod_cast hq' : (0 : ℝ) < q)).mpr
      rw [add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := N) hq').le
    exact (mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg).trans_eq
      (by ring)

theorem mangoldtSum_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ mangoldtSum N ∧ mangoldtSum N ≤ Real.log N + 7 := by
  obtain ⟨hl,hu⟩ := mangoldtSum_tight hN
  exact ⟨hl,by linarith⟩

theorem remainder_tight {y : ℝ} (hy : 1 ≤ y) : -2 ≤ remainder y ∧ remainder y ≤ 6 := by
  have hn := (Nat.one_le_floor_iff y).mpr hy
  have h : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have h' : (0 : ℝ) < ⌊y⌋₊ := zero_lt_one.trans_le h
  have e := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hy) h')
  rw [Real.log_div (by linarith) h'.ne'] at e
  have e2 : y / ⌊y⌋₊ ≤ 2 := (div_le_iff₀ h').mpr (by linarith [Nat.lt_floor_add_one y])
  have e3 := Real.log_le_log h' (Nat.floor_le (zero_le_one.trans hy))
  obtain ⟨hl, hu⟩ := mangoldtSum_tight hn
  unfold remainder
  constructor <;> linarith

theorem remainder_bounds {y : ℝ} (hy : 1 ≤ y) : -2 ≤ remainder y ∧ remainder y ≤ 7 := by
  obtain ⟨hl,hu⟩ := remainder_tight hy
  exact ⟨hl,by linarith⟩

/-- The normalization of (1a) includes Euler's constant. -/
def delta (y : ℝ) := remainder y + Real.eulerMascheroniConstant

theorem delta_bounds {y : ℝ} (hy : 1 ≤ y) :
    -(3/2) < delta y ∧ delta y < 20 / 3 := by
  obtain ⟨hl,hu⟩ := remainder_tight hy
  unfold delta
  constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
    Real.eulerMascheroniConstant_lt_two_thirds]

theorem delta_abs {y : ℝ} (hy : 1 ≤ y) : |delta y| ≤ 7 := by
  obtain ⟨hl,hu⟩ := delta_bounds hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem remainder_abs {y : ℝ} (hy : 1 ≤ y) : |remainder y| ≤ 7 := by
  obtain ⟨h, h'⟩ := remainder_bounds hy
  exact abs_le.mpr ⟨by linarith, h'⟩

end PrimeGaps
