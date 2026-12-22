import LongPeriod
import PoolBounds
import Mathlib.Algebra.BigOperators.Intervals

/-! The long dyadic intervals in the exceptional-divisor estimate. -/

open Finset

namespace FourSelmer
noncomputable section

variable {Z T : ℕ} {Q A : Finset ℕ}

private theorem off_diagonal (hq : Pool Z Q) (p q : ℕ) (hp : p ∈ Q) (hr : q ∈ Q)
    (a T : ℕ) :
    (∑ k ∈ range T, J (a+k) p * J (a+k) q) ≤
    (if p = q then (T : ℝ) else 0) + (Z : ℝ)^2 := by
  split_ifs with e
  · subst q
    calc
      _ ≤ ∑ _ ∈ range T, (1 : ℝ) := sum_le_sum fun k _ => by
        rw [← pow_two]
        exact J_sq_le _ _
      _ ≤ _ := by simp
  · obtain ⟨h₁,h₂,h₃⟩ := hq p hp
    obtain ⟨h₄,h₅,h₆⟩ := hq q hr
    have hsf := Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h₁ h₄).mpr e,h₁.squarefree,h₄.squarefree⟩
    have hod : Odd (p*q) := Nat.odd_mul.mpr
      ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega)⟩
    have hlarge : 1 < p*q := one_lt_mul_of_lt_of_le h₁.one_lt h₄.pos
    have h := period_bound hlarge hsf hod a T
    simp only [J,jacobiSym.mul_right' _ h₁.ne_zero h₄.ne_zero, Int.cast_mul] at h
    refine h.trans ?_
    rw [zero_add,pow_two]
    exact_mod_cast Nat.mul_le_mul h₃ h₆

/-- The diagonal costs NT. Each off-diagonal costs at most Z²,
independently of the length T. -/
theorem long_moment (hq : Pool Z Q) (a T : ℕ) :
    (∑ g ∈ Ico a (a+T), (∑ q ∈ Q, J g q)^2) ≤
      (Q.card : ℝ) * T + (Q.card : ℝ)^2 * (Z : ℝ)^2 := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, ∑ k ∈ range T, J (a+k) p * J (a+k) q := by
      simp_rw [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, ((if p = q then (T : ℝ) else 0) + (Z : ℝ)^2) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq' => off_diagonal hq p q hp hq' a T
    _ = ∑ _ ∈ Q, ((T : ℝ) + Q.card * (Z : ℝ)^2) := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_add_distrib]
      simp [hp]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem score_reverse (hq : Pool Z Q) {g : ℕ} (hg : Odd g) :
    score Q g = ∑ q ∈ Q, J g q := by
  unfold score J
  refine sum_congr rfl fun q h => ?_
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (hq q h).2.1 hg]

/-- After division by T N² this gives 9(1/N + Z²/T). -/
theorem long_reciprocal (ht : 0 < T) (hq : Pool Z Q)
    (ha : ∀ g ∈ A, T < g ∧ g ≤ 2*T ∧ Odd g ∧ Exceptional Q g) :
    (∑ g ∈ A, (g : ℝ)⁻¹) * T * (Q.card : ℝ)^2 ≤
      9 * ((Q.card : ℝ) * T + (Q.card : ℝ)^2 * (Z : ℝ)^2) := by
  have hs : A ⊆ Ico (T+1) (T+1+T) := by
    intro g h
    obtain ⟨h₁,h₂,_⟩ := ha g h
    exact mem_Ico.mpr (by omega)
  have hx := (sum_le_sum_of_subset_of_nonneg hs
    (fun g _ _ => sq_nonneg (∑ q ∈ Q, J g q))).trans (long_moment hq (T+1) T)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 9))
  rw [sum_mul,sum_mul,mul_sum]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hgt,_,ho,he⟩ := ha g hg
  rw [← score_reverse hq ho]
  have hw : (g : ℝ)⁻¹ * T ≤ 1 := by
    rw [inv_mul_le_iff₀ (by exact_mod_cast ht.trans hgt : 0 < (g : ℝ)),mul_one]
    exact_mod_cast hgt.le
  refine (mul_le_of_le_one_left (sq_nonneg _) hw).trans ?_
  simpa [mul_pow,show (3 : ℝ)^2 = 9 by norm_num] using
    (pow_le_pow_left₀ (by positivity) (exceptional_score hq ho he) 2)

#print axioms long_moment
#print axioms long_reciprocal
end
end FourSelmer
