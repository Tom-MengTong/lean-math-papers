import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! An elementary subpower bound, uniform also when the argument is
small. The exceptional prime factors are counted just once each. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.SmallDiv
open Finset Real

variable {δ : ℝ}

def small (δ : ℝ) := ⌈exp (1/δ)⌉₊
def fee (δ : ℝ) := 1 + 1/(δ*log 2)
def C (δ : ℝ) := fee δ ^ small δ

theorem fee_ge (hd : 0 < δ) : 1 ≤ fee δ := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold fee
  exact le_add_of_nonneg_right (by positivity)

theorem C_pos (hd : 0 < δ) : 0 < C δ :=
  pow_pos (zero_lt_one.trans_le (fee_ge hd)) _

theorem factor (hd : 0 < δ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (m:ℝ)+1 ≤ (if p ∈ range (small δ) then fee δ else 1) *
      exp (δ * (m * log p)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlog := log_le_log (by norm_num) hp2
  have h0 : 0 ≤ δ * (m * log p) :=
    mul_nonneg hd.le (mul_nonneg (by positivity) (hl.le.trans hlog))
  split
  next =>
    have he := add_one_le_exp (δ*((m:ℝ)*log p))
    have h1 : (m:ℝ) ≤ exp (δ*(m*log p)) / (δ*log 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ δ*(m:ℝ) by positivity),he]
    unfold fee
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [h1,h0,he]
  next hn =>
    rw [one_mul]
    have hne := Nat.le_of_not_lt (mt mem_range.mpr hn)
    have hp' : exp (1/δ) ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr hne)
    have hl' : 1/δ ≤ log p := by simpa using log_le_log (exp_pos _) hp'
    have hu := (div_le_iff₀ hd).mp hl'
    linarith only [add_one_le_exp (δ*((m:ℝ)*log p)),mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (m:ℝ) by positivity)]

theorem log_decomp {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p) = log n := by
  have hh : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  conv_rhs => rw [hh,log_prod (fun p hp => pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [log_pow]

theorem divisor_le (hd : 0 < δ) (n : ℕ) :
    (n.divisors.card:ℝ) ≤ C δ * exp (δ * log n) := by
  by_cases hn : n = 0
  · simpa [hn] using (C_pos hd).le
  rw [Nat.card_divisors hn,Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((if p ∈ range (small δ) then fee δ else 1) *
        exp (δ * ((n.factorization p:ℝ) * log p))) := by
      refine prod_le_prod₀ (fun i _ => by positivity) (fun p hp => ?_)
      push_cast
      exact factor hd (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ _ := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum,log_decomp hn,← prod_filter,prod_const]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (fee_ge hd) ?_) (exp_pos _).le
      exact (card_le_card (show (n.primeFactors.filter (· ∈ range (small δ))) ⊆
        range (small δ) from fun _ hp => (mem_filter.mp hp).2)).trans_eq (card_range _)

theorem exp_bound (hd : 0 < δ) {n : ℕ} {t : ℝ} (hn : (n:ℝ) ≤ exp t) :
    (n.divisors.card:ℝ) ≤ C δ * exp (δ * t) := by
  by_cases hz : n = 0
  · rw [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
    exact mul_nonneg (C_pos hd).le (exp_pos _).le
  have hlog : log n ≤ t := by
    simpa using log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hn
  exact (divisor_le hd _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hd.le)) (C_pos hd).le)

end PrimeGaps.SmallDiv
