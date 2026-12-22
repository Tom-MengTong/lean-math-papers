import Stationary
import UnitCRT
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction

/-! The complete unit sum in §5 of the four-Selmer manuscript. -/

open Finset RML.ExpSum.Weil

namespace FourSelmer

/-- The two parity cases in the paper are handled by d = p^(a/2 rounded down). -/
theorem higher_prime_power (p a : ℕ) [Fact p.Prime] (ha : 2 ≤ a)
    (ho : Odd (p^a)) (u v : ZMod (p^a)) (hu : IsUnit u) :
    ‖unitSum u v‖ ≤ 2 * Real.sqrt (p^a : ℕ) := by
  have hp : p.Prime := Fact.out
  have : NeZero a := ⟨by omega⟩
  apply stationary_bound (d := p^(a/2)) _ _ _ _ hu v
  · exact one_lt_pow₀ hp.one_lt (by omega)
  · rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  · rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  · simpa using (ZMod.isUnit_iff_coprime 2 (p ^ a)).mpr (Nat.coprime_two_left.mpr ho)

private def Good (n : ℕ) : Prop :=
  ∀ _hn : NeZero n, Odd n → ∀ u v : ZMod n, IsUnit u →
    ‖kloostermanUnitSum n v u‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n

private theorem good_prime (p : ℕ) (hp : p.Prime) : Good p := by
  have : Fact p.Prime := ⟨hp⟩
  intro _ _ u v hu
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  rw [hcard]
  push_cast
  exact kloostermanUnitSum_prime_le_two_sqrt_of_not_both_zero
    prime_bound p v u (Or.inr hu.ne_zero)

private theorem good_prime_power (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Good (p^a) := by
  by_cases ha1 : a = 1
  · exact Eq.mpr (congrArg Good (show p^a = p by rw [ha1, pow_one])) (good_prime p hp)
  have : Fact p.Prime := ⟨hp⟩
  intro _ ho u v hu
  apply (higher_prime_power p a (by omega) ho u v hu).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Nat.divisors_prime_pow hp, card_map, card_range]
  exact_mod_cast (show 2 ≤ a + 1 by omega)

private theorem good_one : Good 1 := by
  intro _ _ u v _
  have h : (univ : Finset (ZMod 1)ˣ) = {1} := by
    ext x
    simp only [mem_univ, mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  rw [kloostermanUnitSum, h, sum_singleton, ZMod.stdAddChar_apply, Circle.norm_coe]
  simp

private theorem good_coprime (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (h : m.Coprime n) (hM : Good m) (hN : Good n) : Good (m*n) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro _ ho u v hu
  rw [norm_kloostermanUnitSum_crt h, h.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
    Real.sqrt_mul (by positivity), mul_mul_mul_comm]
  exact mul_le_mul (hM inferInstance (Nat.Odd.of_mul_left ho) _ _ (crt_local_left_isUnit h hu))
    (hN inferInstance (Nat.Odd.of_mul_right ho) _ _ (crt_local_right_isUnit h hu)) (norm_nonneg _) (by positivity)

/-- The complete Kloosterman bound with a unit linear coefficient. -/
theorem odd_kloosterman (n : ℕ) [NeZero n] (ho : Odd n) (u v : ZMod n) (hu : IsUnit u) :
    ‖unitSum u v‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n := by
  have h0 : Good 0 := by
    intro h
    exact False.elim (h.out rfl)
  exact Nat.recOnPosPrimePosCoprime (motive := Good)
    good_prime_power h0 good_one good_coprime n inferInstance ho u v hu

/-- The same estimate with the positive-exponential convention of the paper.
The input integers may have either sign. -/
theorem odd_kloosterman_exp (n : ℕ) [NeZero n] (ho : Odd n)
    (u v : ℤ) (hu : IsCoprime u (n : ℤ)) :
    ‖∑ x : (ZMod n)ˣ, Complex.exp (2 * Real.pi * Complex.I *
      (((u : ZMod n) * (x : ZMod n) + (v : ZMod n) * (↑x⁻¹ : ZMod n)).val : ℂ) / n)‖ ≤
    (n.divisors.card : ℝ) * Real.sqrt n := by
  have h : IsUnit (u : ZMod n) := by
    obtain ⟨r,s,h⟩ := hu
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) h
    push_cast at hh
    rw [ZMod.natCast_self, mul_zero, add_zero] at hh
    exact IsUnit.of_mul_eq_one (r : ZMod n) ((mul_comm _ _).trans hh)
  have H := odd_kloosterman n ho u v h
  simpa only [unitSum, phase, ZMod.stdAddChar_apply, ZMod.toCircle_apply] using H

#print axioms higher_prime_power
#print axioms odd_kloosterman
#print axioms odd_kloosterman_exp
end FourSelmer
