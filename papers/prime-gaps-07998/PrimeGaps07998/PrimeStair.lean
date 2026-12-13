import PrimeGaps07998.EulerMass
import Mathlib.Data.Nat.Choose.Factorization

/-! A lower staircase for log p / p, with an elementary uniform
remainder. The missing powers are bounded before any smoothing. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Finset Real LocalMass

def small (n : ℕ) := (Icc 1 n).filter Nat.Prime

theorem primes (n : ℕ) : AllPrime (small n) := fun _ hp => (mem_filter.mp hp).2

theorem log_factorial (n : ℕ) : logSum n = log n.factorial := by
  induction n with
  | zero => simp [logSum]
  | succ n ih =>
    unfold logSum at ih ⊢
    have hn := Nat.factorial_pos n
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by positivity),ih,add_comm]

theorem prime_set (n : ℕ) : n.factorial.primeFactors = small n := by
  ext p
  rw [Nat.mem_primeFactors,small,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨h.1.one_le,h.1.dvd_factorial.mp h.2.1⟩,h.1⟩,
    fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1.2,(Nat.factorial_pos _).ne'⟩⟩

theorem log_fact_sum (n : ℕ) : logSum n =
    ∑ p ∈ small n, (n.factorial.factorization p:ℝ) * log p := by
  have eq : (∏ p ∈ small n, (p:ℝ) ^ n.factorial.factorization p) = (n.factorial:ℝ) := by
    rw [← prime_set]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos n).ne').symm
  rw [log_factorial,← eq,log_prod]
  · exact sum_congr rfl fun p _ => log_pow _ _
  · intro p hp
    have := (primes n p hp).pos
    positivity

theorem valuation_cost (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n.factorial.factorization p:ℝ) * log p ≤
      n * (log p / p + charge p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ := zero_lt_one.trans hp'
  have hp₁ := sub_pos.mpr hp'
  have h : (n.factorial.factorization p:ℝ) ≤ (n:ℝ) / (p-1) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp.one_le]
    exact (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp n)).trans
      Nat.cast_div_le
  refine (mul_le_mul_of_nonneg_right h (log_natCast_nonneg _)).trans ?_
  calc
    _ = n * (log p / p + log p / ((p:ℝ)*(p-1))) := by field_simp;ring
    _ ≤ _ := by
      unfold charge
      gcongr
      linarith

def step (n : ℕ) := if n.Prime then log n/n else 0
def stairs (n : ℕ) := ∑ p ∈ Icc 1 n, step p

theorem step_nn (n : ℕ) : 0 ≤ step n := by
  unfold step
  split
  · exact div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem stairs_eq (n : ℕ) : stairs n = ∑ p ∈ small n, log p / p := by
  simp only [stairs,step,small,sum_filter]

theorem stairs_lower (n : ℕ) : log (n+1:ℝ) ≤ stairs n + 40 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · norm_num [stairs]
  have hp : (0:ℝ) < n := by positivity
  have h : (n:ℝ) * (log n - 1) ≤ (n:ℝ) * (stairs n + 36) := by
    refine (logSum_bounds hn).1.trans ?_
    rw [log_fact_sum,stairs_eq]
    refine (sum_le_sum fun p h => valuation_cost n (primes n p h)).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (charge_sum (primes n)) _) hp.le
  have h₁ := le_of_mul_le_mul_left h hp
  have h₂ : log (n+1:ℝ) ≤ log (2*n) :=
    log_le_log (by positivity) (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn])
  rw [log_mul (by norm_num) hp.ne'] at h₂
  linarith only [h₁,h₂,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end PrimeGaps.Height
