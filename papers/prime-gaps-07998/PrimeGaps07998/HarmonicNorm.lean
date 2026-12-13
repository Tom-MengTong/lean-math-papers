import PrimeGaps07998.EulerMass
import PrimeGaps07998.Orthogonality
import PrimeGaps07998.FiveColumns

/-!
# A direct bound for real sieve columns

For the bounded-norm step of (1a) there is no need to call the
asymptotic expansion (A). This proof is uniform even for short prefixes.
-/
noncomputable section
namespace PrimeGaps
open Finset Filter LocalMass

namespace Radical

def series (K : Finset ℕ) (L : ℝ) (f : Column) (S : Finset ℕ) : ℝ :=
  ∑ k ∈ K, mass L k * f k * basis S k.primeFactors

variable {K P : Finset ℕ} {N : ℕ} {L : ℝ}

theorem series_eq (K : Finset ℕ) (L : ℝ) (f : Column) {n : ℕ} (hn : n ≠ 0) :
    series K L f n.primeFactors = sieve K L f n := by
  simp only [series,sieve,basis_local hn]

theorem product_series (hP : AllPrime P) (hc : ∀ k ∈ K, k.primeFactors ⊆ P)
    (L : ℝ) (f g : Column) :
    ∑ S ∈ P.powerset, wt S * series K L f S * series K L g S =
      Z P / L * ∑ k ∈ K, mass L k * f k * g k := by
  calc
    _ = ∑ k ∈ K, ∑ l ∈ K, mass L k * mass L l * inner P k.primeFactors l.primeFactors *
          (f k * g l) := by
      have hex (S : Finset ℕ) : wt S * series K L f S * series K L g S =
          ∑ k ∈ K, ∑ l ∈ K, wt S * (mass L k * f k * basis S k.primeFactors) *
            (mass L l * g l * basis S l.primeFactors) := by
        rw [series,mul_sum,series,sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _
      simp only [hex]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [inner,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_eq_single_of_mem k hk]
      · rw [matrix hP (hc _ hk) (hc _ hk),ite_eq_left rfl]; ring
      · intro l hl hn
        rw [matrix hP (hc _ hk) (hc _ hl),ite_eq_right (Ne.symm hn),zero_mul]

theorem harm_le_product (hP : AllPrime P) (hc : ∀ k ∈ K, k.primeFactors ⊆ P)
    (hn : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ P) (L : ℝ) (f : Column) :
    harm N (sieve K L f) (sieve K L f) ≤ Z P / L * ∑ k ∈ K, mass L k * f k * f k := by
  rw [← product_series hP hc L f f]
  simp only [mul_assoc (wt _) (series _ _ _ _) (series _ _ _ _), ← sq]
  refine le_trans ?_ (dominate hP hn (series K L f))
  exact le_of_eq (sum_congr rfl fun _ hn => by rw [series_eq _ _ _ (Nat.ne_of_gt (mem_Icc.mp hn).1),sq])

def base (N : ℕ) := (Icc 1 N).filter Nat.Prime

theorem base_primes (N : ℕ) : AllPrime (base N) := fun _ hn => (mem_filter.mp hn).2

theorem base_covers {n : ℕ} (hn : n ∈ Icc 1 N) : n.primeFactors ⊆ base N := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,
    (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2⟩,hp⟩

end Radical

open Radical

theorem mass_total_le_two {N : ℕ} {L : ℝ} (hb : 100 ≤ L) (hl : Real.log N ≤ L) :
    ∑ k ∈ Icc 1 N, mass L k ≤ 2 := by
  have hp : 0 < L := by linarith
  have hm : ∀ k, mass L k = unscaled k / L := fun k => by
    rw [mass,unscaled,mul_comm L,div_mul_eq_div_div]
  simp only [hm,← sum_div]
  apply (div_le_iff₀ hp).mpr
  linarith only [(unscaled_bounds N).2,harmonic_le_one_add_log N,hb,hl]

theorem sieve_harm_bound {N : ℕ} {L : ℝ} {K : Finset ℕ} (hb : 100 ≤ L)
    (hl : Real.log N ≤ L) (hs : K ⊆ Icc 1 N)
    {f : Column} (hf : ∀ k ∈ K, |f k| ≤ 1) :
    harm N (sieve K L f) (sieve K L f) ≤ 10 := by
  by_cases h0 : N = 0
  · simp [h0,harm]
  have hp : 0 < L := by linarith
  have hn : 1 ≤ N := Nat.pos_of_ne_zero h0
  have hz : Z (base N) / L ≤ 5 :=
    (div_le_iff₀ hp).mpr (Z_bound (base_primes N) (filter_subset _ _) hn hl hb)
  have hmass : ∑ k ∈ K, mass L k * f k * f k ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ K, mass L k := by
        refine sum_le_sum fun k hk => ?_
        rw [mul_assoc,← sq]
        have h := pow_le_pow_left₀ (abs_nonneg (f k)) (hf k hk) 2
        rw [sq_abs,one_pow] at h
        exact mul_le_of_le_one_right (mass_nonneg hp.le _) h
      _ ≤ ∑ k ∈ Icc 1 N, mass L k :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mass_nonneg hp.le _
      _ ≤ _ := mass_total_le_two hb hl
  refine (harm_le_product (base_primes N) (fun _ hk => base_covers (hs hk))
    (fun _ hn => base_covers hn) L f).trans ?_
  have h := mul_le_mul_of_nonneg_left hmass (div_nonneg (Z_pos (base_primes N)).le hp.le)
  linarith only [h,hz]

end PrimeGaps
