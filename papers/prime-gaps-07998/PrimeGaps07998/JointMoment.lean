import PrimeGaps07998.DivisorLaw
import PrimeGaps07998.Coefficient

/-!
# Joint moments for the two actual divisor expansions

The test distribution can be a harmonic prefix or the product law
after deleting a prime. Ordered pairs and both original cutoffs are
retained. The auxiliary prime 0 means no deletion.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset LocalMass Radical
open scoped ArithmeticFunction ArithmeticFunction.Moebius

abbrev ids (K : ℕ) := Icc 1 K
abbrev low (K : ℕ) := Radical.base K
abbrev R (K : ℕ) (L : ℝ) (f : Column) := sieve (ids K) L f
abbrev cf (K : ℕ) (L : ℝ) (f : Column) := coeff (ids K) L f

def block (K : ℕ) (L : ℝ) (f g : Column) (q r : ℕ) :=
  cf K L f q * cf K L g r / q.lcm r

def masked (K : ℕ) (L : ℝ) (f g : Column) (p : ℕ) :=
  ∑ q ∈ ids K, ∑ r ∈ ids K, if p ∈ joint q r then 0 else block K L f g q r

def diag (K : ℕ) (L : ℝ) (f g : Column) :=
  ∑ k ∈ ids K, mass L k * f k * g k

theorem cf_zero {q : ℕ} (h : ¬Squarefree q) (K : ℕ) (L : ℝ) (f : Column) :
    cf K L f q = 0 := by simp [cf,coeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem distribute {ι : Type*} (s : Finset ι) (v : ι → ℕ) (w : ι → ℝ)
    (K : ℕ) (L : ℝ) (f g : Column) :
    ∑ i ∈ s, w i * R K L f (v i) * R K L g (v i) =
    ∑ q ∈ ids K, ∑ r ∈ ids K, cf K L f q * cf K L g r *
      ∑ i ∈ s, if q ∣ v i ∧ r ∣ v i then w i else 0 := by
  have h (i : ι) : w i * R K L f (v i) * R K L g (v i) =
      ∑ q ∈ ids K, ∑ r ∈ ids K, cf K L f q * cf K L g r *
        (if q ∣ v i ∧ r ∣ v i then w i else 0) := by
    unfold R ids
    rw [sieve_expansion (covers_Icc K) L f, mul_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [sieve_expansion (covers_Icc K) L g,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases hq : q ∣ v i <;> by_cases hr : r ∣ v i <;> simp [hq,hr,cf,ids]
    ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem mask_value (p K : ℕ) (L : ℝ) (f g : Column) :
    ∑ S ∈ (low K).powerset, wt S * R K L f (value (S.erase p)) *
      R K L g (value (S.erase p)) = Z (low K) * masked K L f g p := by
  rw [distribute,masked,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have ht : joint q r ⊆ low K := union_subset (base_covers hq) (base_covers hr)
  unfold block
  by_cases h : Squarefree q
  · by_cases h' : Squarefree r
    · rw [deletion (base_primes K) ht h h' p]
      split <;> ring
    · simp [cf_zero h']
  · simp [cf_zero h]

theorem mask_zero (K : ℕ) (L : ℝ) (f g : Column) :
    masked K L f g 0 = diag K L f g / L := by
  apply mul_left_cancel₀ (Z_pos (base_primes K)).ne'
  rw [← mask_value, ← mul_div_assoc, mul_comm (Z _), mul_div_assoc, mul_comm]
  have he : ∀ S ∈ (low K).powerset, S.erase 0 = S := by
    intro S hs
    exact erase_eq_of_notMem fun h => (base_primes K _ ((mem_powerset.mp hs) h)).ne_zero rfl
  refine Eq.trans ?_ (product_series (base_primes K) (K := ids K)
    (fun _ hn => base_covers hn) L f g)
  refine sum_congr rfl fun S hs => ?_
  have hp := (base_primes K).sub (mem_powerset.mp hs)
  have hz := (value_pos hp).ne'
  unfold R
  rw [he S hs,← series_eq _ _ _ hz,← series_eq _ _ _ hz,value_factors hp]

end PrimeGaps.Pair
