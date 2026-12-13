import PrimeGaps07998.EdgeMain

/-!
# Transferring the two jump columns back to the same integer

The second prime q is kept distinct from p until their common diagonal
is evaluated. The cutoff on kp and on kpq is never relaxed.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

def arc (K : ℕ) (L : ℝ) (f g : Column) (k q : ℕ) :=
  primeWeight L q * (f k * liftPrime K q g k + g k * liftPrime K q f k)

def row (K : ℕ) (L t : ℝ) (f g : Column) (k : ℕ) :=
  (t - scale L k) * f k * g k + ∑ q ∈ low K, arc K L f g k q

theorem main_rows (K : ℕ) (L t : ℝ) (f g : Column) :
    main K L t f g = ∑ k ∈ ids K, mass L k * row K L t f g k := rfl

variable {K p k q : ℕ}

theorem scale_mul (L : ℝ) (hk : 0 < k) (hp : 0 < p) :
    scale L (k*p) = scale L k + scale L p := by
  simp only [scale,Nat.cast_mul,Real.log_mul (by positivity : (k:ℝ) ≠ 0)
    (by positivity : (p:ℝ) ≠ 0),add_div]

theorem on_target (hd : p ∣ k) (K : ℕ) (L t : ℝ) (f g : Column) :
    row K L (t-scale L p) (jump K p f) (jump K p g) k =
      row K L t f g k - scale L p * f k * g k := by
  have he (a : Column) (q : ℕ) : liftPrime K q (jump K p a) k = liftPrime K q a k := by
    simp [liftPrime,jump,dvd_mul_of_dvd_left hd q]
  have hi (q : ℕ) : arc K L (jump K p f) (jump K p g) k q = arc K L f g k q := by
    rw [arc,he,he]; simp [arc,jump,hd]
  simp only [row,hi]
  simp only [jump,ite_eq_left hd]
  ring

theorem other_prime (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (hd : ¬p ∣ k)
    (K : ℕ) (f : Column) :
    liftPrime K q (jump K p f) k = liftPrime K q f (k*p) := by
  have h1 : ¬p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
  have h2 : ¬q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have h3 : ¬p ∣ k*q := fun h => (hp.dvd_mul.mp h).elim hd h1
  have h4 : q ∣ k*p ↔ q ∣ k :=
    ⟨fun h => (hq.dvd_mul.mp h).resolve_right h2,fun h => dvd_mul_of_dvd_left h _⟩
  simp only [liftPrime,h4,jump,ite_eq_right h3,mul_right_comm k q p]
  by_cases ht : k*q ≤ K
  · simp [ht]
  · have hu : ¬k*p*q ≤ K := fun h => ht ((Nat.le_mul_of_pos_right (k*q) hp.pos).trans
      (by rwa [mul_right_comm]))
    simp [ht,hu]

theorem on_source (hp : p.Prime) (hk : 0 < k) (hd : ¬p ∣ k) (hu : k*p ≤ K)
    (L t : ℝ) (f g : Column) :
    row K L (t-scale L p) (jump K p f) (jump K p g) k =
      row K L t f g (k*p) + 2 * primeWeight L p * f (k*p) * g (k*p) := by
  have hpm : p ∈ low K := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hp.one_le,(Nat.le_mul_of_pos_left _ hk).trans hu⟩,hp⟩
  have hi : (∑ q ∈ low K, arc K L (jump K p f) (jump K p g) k q) =
      (∑ q ∈ low K, arc K L f g (k*p) q) +
        2 * primeWeight L p * f (k*p) * g (k*p) := by
    rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single_of_mem p hpm]
    · simp only [arc,liftPrime,jump,ite_eq_right hd,ite_eq_left hu,ite_eq_left (dvd_mul_left p k)]
      ring
    · intro q hq hne
      have h := other_prime hp (base_primes _ _ hq) hne hd K
      rw [arc,h,h]
      simp [arc,jump,hd,hu]
  rw [row,row,hi,scale_mul L hk hp.pos]
  simp only [jump,ite_eq_right hd,ite_eq_left hu]
  ring

theorem off_source (hd : ¬p ∣ k) (hu : ¬k*p ≤ K)
    (L t : ℝ) (f g : Column) :
    row K L (t-scale L p) (jump K p f) (jump K p g) k = 0 := by
  simp [row,arc,jump,hd,hu]

end PrimeGaps.Pair
