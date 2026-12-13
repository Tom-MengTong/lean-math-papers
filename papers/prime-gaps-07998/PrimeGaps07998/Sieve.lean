import PrimeGaps07998.FiveColumns
import Mathlib.Data.Nat.Totient

/-!
# The internal divisor expansion and the harmonic cancellation (1a)

K is an actual finite prefix. No estimates on a divisor sum, no independence
assumptions and no external prime theorem enter these identities.
-/

noncomputable section
open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace PrimeGaps

def mass (L : ℝ) (k : ℕ) : ℝ := (μ k : ℝ) ^ 2 / (L * k.totient)
def scale (L : ℝ) (k : ℕ) : ℝ := Real.log k / L
def primeWeight (L : ℝ) (p : ℕ) : ℝ := scale L p / ((p : ℝ) - 1)

theorem mass_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 ≤ mass L k := by
  exact div_nonneg (sq_nonneg _) (mul_nonneg hL (Nat.cast_nonneg _))

@[simp] theorem mass_one (L : ℝ) : mass L 1 = 1 / L := by
  simp [mass]

/-- The coefficient transport is valid also for non-squarefree k, when both
sides vanish. No division by the Möbius function is needed. -/
theorem mass_mul_prime {k p : ℕ} (hp : p.Prime) (h : ¬p ∣ k) (L : ℝ) :
    mass L (k * p) = mass L k / ((p : ℝ) - 1) := by
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm
  simp only [mass, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_mul hc, Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, Int.cast_neg,
    mul_neg_one, neg_sq]
  rw [← mul_assoc, div_mul_eq_div_div]

theorem transport {k p : ℕ} (hp : p.Prime) (h : ¬p ∣ k) (L : ℝ) :
    mass L k * primeWeight L p = mass L (k * p) * scale L p := by
  rw [mass_mul_prime hp h, primeWeight]
  ring

def cut (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => if q ∣ d then (q : ℝ) else 0, by simp⟩

theorem cut_eval (d q : ℕ) : cut d q = if q ∣ d then (q : ℝ) else 0 := rfl

theorem cut_mult (d : ℕ) : (cut d).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [cut_eval], ?_⟩
  intro u w _ _ huw
  have iff_dvd : u * w ∣ d ↔ u ∣ d ∧ w ∣ d :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right u w) h, dvd_trans (dvd_mul_left w u) h⟩,
      fun h => huw.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hu : u ∣ d <;> by_cases hw : w ∣ d <;>
    simp [cut_eval, iff_dvd, hu, hw]

def localFactor (d k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (1 - cut d p)

def sieve (K : Finset ℕ) (L : ℝ) (f : Column) : Column :=
  fun d => ∑ k ∈ K, mass L k * f k * localFactor d k

def coeff (K : Finset ℕ) (L : ℝ) (f : Column) (q : ℕ) : ℝ :=
  ∑ k ∈ K, if q ∈ k.divisors then mass L k * f k * (μ q : ℝ) * q else 0

/-- The coefficient support is allowed to be larger than the minimal support. -/
def Covers (K D : Finset ℕ) : Prop := ∀ k ∈ K, k.divisors ⊆ D

theorem covers_Icc (N : ℕ) : Covers (Icc 1 N) (Icc 1 N) := by
  intro k hk q hq
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq, (Nat.divisor_le hq).trans (mem_Icc.mp hk).2⟩

private theorem extend_sum (D : Finset ℕ) {k : ℕ} (hk : k.divisors ⊆ D)
    (g : ℕ → ℝ) :
    ∑ q ∈ D, (if q ∈ k.divisors then g q else 0) = ∑ q ∈ k.divisors, g q := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hk]

theorem sieve_expansion {K D : Finset ℕ} (hc : Covers K D) (L : ℝ) (f : Column) (d : ℕ) :
    sieve K L f d = ∑ q ∈ D, if q ∣ d then coeff K L f q else 0 := by
  unfold sieve coeff
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  by_cases hs : Squarefree k
  · rw [localFactor,
      ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
        (cut d) (cut_mult d) hs, mul_sum,
      ← extend_sum D (hc k hk)]
    refine sum_congr rfl fun q _ => ?_
    simp only [cut_eval]
    split_ifs <;> ring
  · simp [mass, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem sum_mu_divisors (k : ℕ) :
    ∑ q ∈ k.divisors, (μ q : ℝ) = if k = 1 then 1 else 0 := by
  simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.one_apply] using
    (congrArg (fun u : ArithmeticFunction ℝ => u k)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)))

/-- All harmonically weighted internal coefficients cancel except k = 1. -/
theorem harmonic_coeff {K D : Finset ℕ} (hc : Covers K D) (hu : 1 ∈ K)
    (L : ℝ) (f : Column) : ∑ q ∈ D, coeff K L f q / q = f 1 / L := by
  simp only [coeff, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ K, mass L k * f k * (∑ q ∈ k.divisors, (μ q : ℝ)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mul_sum, ← extend_sum D (hc k hk)]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ k.divisors
      · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hq).ne'
        simp only [ite_eq_left hq]
        rw [mul_assoc _ (q : ℝ), mul_inv_cancel₀ hq0, mul_one]
      · simp [hq]
    _ = _ := by
      simp [sum_mu_divisors, hu, div_eq_mul_inv, mul_comm]

/-- Exact factorization of the residual containing Δ, including the sign.
The second column here may be any finite array. -/
theorem harmonic_residual {K D : Finset ℕ} (hc : Covers K D) (hu : 1 ∈ K)
    (L h : ℝ) (f ν Δ : Column) (B : Finset ℕ) :
    -h * (∑ n ∈ B, ∑ q ∈ D, (ν n / n * Δ n) * (coeff K L f q / q)) =
      -(h * f 1 / L) * ∑ n ∈ B, ν n / n * Δ n := by
  simp only [← mul_sum, harmonic_coeff hc hu, ← sum_mul]
  ring

end PrimeGaps
