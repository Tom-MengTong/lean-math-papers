import PrimeGaps07998.Neighbours

/-!
# Prime-power shifts with the nonunit case and the original cutoff

The paired coefficients in the two branches are evaluated at precisely k
and kp. A factor p already present in k forces mass(kp) to vanish. The
shifted target d can itself be divisible by p.
-/
noncomputable section
open Finset
namespace PrimeGaps

def omitPrime (p : ℕ) (g : Column) : Column :=
  fun k => if p ∣ k then 0 else g k

def liftPrime (N p : ℕ) (g : Column) : Column :=
  fun k => if p ∣ k then 0 else if k * p ≤ N then g (k * p) else 0

theorem mass_repeat {p k : ℕ} (hp : Nat.Prime p) (hpk : p ∣ k) (L : ℝ) :
    mass L (k * p) = 0 := by
  have h : ¬ Squarefree (k * p) := fun hk =>
    Nat.squarefree_iff_prime_squarefree.mp hk p hp (mul_dvd_mul hpk dvd_rfl)
  simp [mass, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem factor_new {p k : ℕ} (hp : Nat.Prime p) (hpk : ¬p ∣ k) (d : ℕ) :
    localFactor d (k * p) = (1 - cut d p) * localFactor d k := by
  have hk : k ≠ 0 := by rintro rfl; exact hpk (dvd_zero p)
  have hnf : p ∉ k.primeFactors := fun h => hpk (Nat.mem_primeFactors.mp h).2.1
  rw [localFactor, Nat.primeFactors_mul hk hp.ne_zero, hp.primeFactors, union_comm,
    singleton_union, prod_insert hnf, localFactor]

theorem factor_shift {p k : ℕ} (hp : Nat.Prime p) (hpk : ¬p ∣ k) (d j : ℕ) :
    localFactor (d * p ^ j) k = localFactor d k := by
  refine prod_congr rfl fun r hr => ?_
  obtain ⟨hrp, hrk, _⟩ := Nat.mem_primeFactors.mp hr
  have hn : ¬ r ∣ p ^ j := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h)
    exact hpk (e ▸ hrk)
  simp [cut_eval, hrp.dvd_mul, hn]

theorem sum_multiples {p : ℕ} (hp : 0 < p) (N : ℕ) (F : Column) :
    ∑ n ∈ Icc 1 N with p ∣ n, F n =
      ∑ k ∈ Icc 1 N with k * p ≤ N, F (k * p) := by
  symm
  refine sum_bij (fun k _ => k * p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk', hle⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk').1 hp, hle⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ e => Nat.mul_right_cancel hp e
  · intro n hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn'
    have hc := Nat.div_mul_cancel hd
    have hj := Nat.div_pos (Nat.le_of_dvd hn1 hd) hp
    refine ⟨n / p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,
      (Nat.div_le_self _ _).trans hnN⟩, ?_⟩, hc⟩
    rwa [hc]

theorem sieve_remove {p : ℕ} (hp : Nat.Prime p) (N d : ℕ) (L : ℝ) (g : Column) :
    sieve (Icc 1 N) L g d - sieve (Icc 1 N) L (omitPrime p g) d =
    (1 - cut d p) / ((p : ℝ) - 1) * sieve (Icc 1 N) L (liftPrime N p g) d := by
  let F : Column := fun k => mass L k * g k * localFactor d k
  calc
    _ = ∑ n ∈ Icc 1 N with p ∣ n, F n := by
      unfold sieve
      rw [← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases h : p ∣ n <;> simp [omitPrime, h, F]
    _ = _ := by
      rw [sum_multiples hp.pos, sum_filter, sieve, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : p ∣ k
      · simp [F, liftPrime, h, mass_repeat hp h]
      by_cases hN : k * p ≤ N
      · simp only [F, liftPrime, h, hN, ite_true, ite_false, mass_mul_prime hp h, factor_new hp h]
        ring
      · simp [liftPrime, hN, h]

private theorem shift_on_supported {p : ℕ} (hp : Nat.Prime p)
    (N d j : ℕ) (L : ℝ) (f : Column) (hf : ∀ k, p ∣ k → f k = 0) :
    sieve (Icc 1 N) L f (d * p ^ j) = sieve (Icc 1 N) L f d := by
  refine sum_congr rfl fun k _ => ?_
  by_cases h : p ∣ k
  · simp [hf k h]
  rw [factor_shift hp h]

theorem sieve_shift {p j : ℕ} (hp : Nat.Prime p) (hj : j ≠ 0)
    (N d : ℕ) (L : ℝ) (g : Column) :
    sieve (Icc 1 N) L g (d * p ^ j) =
      sieve (Icc 1 N) L (omitPrime p g) d - sieve (Icc 1 N) L (liftPrime N p g) d := by
  have h := sieve_remove hp N (d * p ^ j) L g
  have hpd : p ∣ d * p ^ j := dvd_mul_of_dvd_right (dvd_pow_self p hj) d
  have hp1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hp.one_lt)).ne'
  have he : (1 - (p : ℝ)) / ((p : ℝ) - 1) = -1 := by
    rw [div_eq_iff hp1]; ring
  rw [cut_eval, ite_eq_left hpd, he, shift_on_supported hp N d j L (omitPrime p g)
    (fun k hk => by simp [omitPrime, hk]), shift_on_supported hp N d j L (liftPrime N p g)
    (fun k hk => by simp [liftPrime, hk])] at h
  linarith only [h]

/-- If p already divides d, every positive further power has identical response. -/
theorem sieve_nonunit {p j d : ℕ} (hpd : p ∣ d)
    (N : ℕ) (L : ℝ) (g : Column) :
    sieve (Icc 1 N) L g (d * p ^ j) = sieve (Icc 1 N) L g d := by
  refine sum_congr rfl fun k _ => ?_
  congr 1
  refine prod_congr rfl fun r hr => ?_
  have hrp := (Nat.mem_primeFactors.mp hr).1
  have hh : r ∣ d * p ^ j ↔ r ∣ d := by
    rw [hrp.dvd_mul]
    exact or_iff_left_of_imp fun h => dvd_trans (hrp.dvd_of_dvd_pow h) hpd
  simp only [cut_eval, hh]

end PrimeGaps
