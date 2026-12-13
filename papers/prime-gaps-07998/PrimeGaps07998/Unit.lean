import PrimeGaps07998.Shift

/-! Exact unit row of the cost. The forward sum runs over all prime powers.
A prefix evaluated at d=1 is never identified with the unit column. -/
noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

theorem local_one (k : ℕ) : localFactor 1 k = 1 := by
  refine prod_eq_one fun p hp => ?_
  simp [cut_eval, (Nat.mem_primeFactors.mp hp).1.not_dvd_one]

theorem local_prime_pow {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    localFactor (p ^ j) k = if p ∣ k then 1 - (p : ℝ) else 1 := by
  have he : ∀ q ∈ k.primeFactors, q ≠ p → (1 : ℝ) - cut (p ^ j) q = 1 := by
    intro q hq hne
    have hq' := (Nat.mem_primeFactors.mp hq).1
    have hn : ¬q ∣ p ^ j :=
      fun h => hne ((Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow h))
    simp [cut_eval, hn]
  unfold localFactor
  by_cases hd : p ∣ k
  · have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hk⟩
    rw [ite_eq_left hd, prod_eq_single_of_mem p hm he, cut_eval, ite_eq_left (dvd_pow_self p hj)]
  · rw [ite_eq_right hd]
    exact prod_eq_one fun q hq =>
      he q hq (by intro h; subst q; exact hd (Nat.mem_primeFactors.mp hq).2.1)

theorem sieve_unit_drop {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) (K : Finset ℕ)
    (L : ℝ) (f : Column) :
    sieve K L f 1 - sieve K L f (p ^ j) =
      (p : ℝ) * ∑ k ∈ K with p ∣ k, mass L k * f k := by
  unfold sieve
  rw [← sum_sub_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk, mass]
  rw [local_one, local_prime_pow hp hj hk]
  split_ifs <;> ring

theorem unit_harm {N : ℕ} (hN : 1 ≤ N) (f : Column) : harm N unitCol f = f 1 := by
  unfold harm
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)]
  · simp [unitCol]
  · intro n _ hn
    simp [unitCol, hn]

theorem shift_to_unit (N : ℕ) (L : ℝ) (f : Column) : shift N L f unitCol = 0 := by
  refine sum_eq_zero fun n _ => ?_
  by_cases hn : n = 1
  · simp [hn]
  simp [unitCol, hn]

theorem shift_from_unit (N : ℕ) (L : ℝ) (f : Column) :
    shift N L unitCol f = ∑ n ∈ Icc 1 N, Λ n / L * f n / n := by
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≠ 0 := (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
  rw [sum_eq_single_of_mem n (Nat.mem_divisors_self n hn')]
  · simp [unitCol, Nat.div_self (Nat.pos_of_ne_zero hn')]
  intro q hq hne
  have h : n / q ≠ 1 := by
    intro hh
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)
    rw [hh, mul_one] at he
    exact hne he
  simp [unitCol, h]

theorem cost_unit {N : ℕ} (hN : 1 ≤ N) (L : ℝ) (f : Column) :
    cost N L unitCol f = f 1 - ∑ n ∈ Icc 1 N, Λ n / L * f n / n := by
  rw [cost, unit_harm hN, shift_from_unit, shift_to_unit, sub_zero]

theorem cost_unit_unit {N : ℕ} (hN : 1 ≤ N) (L : ℝ) : cost N L unitCol unitCol = 1 := by
  rw [cost, shift_to_unit, unit_harm hN]
  simp [unitCol]

end PrimeGaps
