import PrimeGaps07998.JointMoment

/-!
# The first logarithmic variation of the joint divisor law

Erasing p from the *sample*, before multiplying the two columns,
replaces each coefficient f(k), p ∤ k, by f(k)+f(kp)/(p−1).
This computes both directed neighbours and the repeated-prime term.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset LocalMass Radical

def project (K p : ℕ) (f : Column) : Column :=
  fun k => omitPrime p f k + liftPrime K p f k / ((p:ℝ)-1)

theorem project_absent {p d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d) (K : ℕ) (L : ℝ)
    (f : Column) : R K L f d = R K L (project K p f) d := by
  have he := sieve_remove hp K d L f
  rw [cut_eval,ite_eq_right hd,sub_zero,sub_eq_iff_eq_add] at he
  unfold R ids
  rw [he,sieve,sieve,mul_sum,← sum_add_distrib,sieve]
  exact sum_congr rfl fun k _ => by unfold project; ring

theorem erase_series {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hs : AllPrime S)
    (K : ℕ) (L : ℝ) (f : Column) :
    R K L f (value (S.erase p)) = series (ids K) L (project K p f) S := by
  have hq := hs.sub (erase_subset p S)
  have hn := (value_pos hq).ne'
  have hd : ¬p ∣ value (S.erase p) := by
    intro h
    have hm := Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩
    rw [value_factors hq] at hm
    exact notMem_erase _ _ hm
  rw [project_absent hp hd]
  unfold R
  rw [← series_eq _ _ _ hn,value_factors hq]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : p ∣ k
  · simp [project,liftPrime,omitPrime,hk]
  · have he : row k.primeFactors p = 1 :=
      ite_eq_right fun hm => hk (Nat.mem_primeFactors.mp hm).2.1
    rw [basis,basis,prod_erase S he]

theorem mask_prime {p : ℕ} (hp : p.Prime) (K : ℕ) (L : ℝ) (f g : Column) :
    masked K L f g p = diag K L (project K p f) (project K p g) / L := by
  apply mul_left_cancel₀ (Z_pos (base_primes K)).ne'
  rw [← mask_value, ← mul_div_assoc, mul_comm (Z _), mul_div_assoc, mul_comm]
  refine Eq.trans ?_ (product_series (base_primes K) (K := ids K)
    (fun _ hn => base_covers hn) L _ _)
  refine sum_congr rfl fun S hs => ?_
  have h := (base_primes K).sub (mem_powerset.mp hs)
  rw [erase_series hp h,erase_series hp h]

def charged (K : ℕ) (L : ℝ) (f g : Column) (p : ℕ) :=
  ∑ k ∈ ids K with p ∣ k, mass L k * f k * g k

def neighbours (K : ℕ) (L : ℝ) (f g : Column) (p : ℕ) :=
  ∑ k ∈ ids K, mass L k * (f k * liftPrime K p g k + g k * liftPrime K p f k) /
    ((p : ℝ) - 1)

theorem charged_eq {p : ℕ} (hp : p.Prime) (K : ℕ) (L : ℝ) (f g : Column) :
    charged K L f g p =
      ∑ k ∈ ids K, mass L k * liftPrime K p f k * liftPrime K p g k / ((p:ℝ)-1) := by
  rw [charged,ids,sum_multiples hp.pos,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : p ∣ k
  · simp [liftPrime,h,mass_repeat hp h]
  · by_cases hd : k*p ≤ K
    · simp only [liftPrime,ite_eq_right h,ite_eq_left hd,mass_mul_prime hp h]
      ring
    · simp [liftPrime,hd,h]

theorem project_diag {p : ℕ} (hp : p.Prime) (K : ℕ) (L : ℝ) (f g : Column) :
    diag K L (project K p f) (project K p g) - diag K L f g =
      neighbours K L f g p + charged K L f g p / ((p:ℝ)-1) - charged K L f g p := by
  have mid : charged K L f g p / ((p:ℝ)-1) =
      ∑ k ∈ ids K, (mass L k * liftPrime K p f k * liftPrime K p g k /
        ((p:ℝ)-1)) / ((p:ℝ)-1) := by rw [charged_eq hp, sum_div]
  rw [mid,neighbours,charged,sum_filter,diag,diag,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : p ∣ k
  · simp [project,omitPrime,liftPrime,h]
  · simp only [project,omitPrime,ite_eq_right h]
    ring

theorem mask_difference {p : ℕ} (hp : p.Prime) (K : ℕ) (L : ℝ) (f g : Column) :
    masked K L f g p - masked K L f g 0 =
      (neighbours K L f g p + charged K L f g p / ((p:ℝ)-1) - charged K L f g p)/L := by
  rw [mask_prime hp,mask_zero,← sub_div,project_diag hp]

end PrimeGaps.Pair
