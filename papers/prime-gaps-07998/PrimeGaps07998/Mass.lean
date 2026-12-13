import PrimeGaps07998.Shift
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A finite alternative to the Euler product in CROSS §1.
Install the local factors of μ²/φ one prime at a time. Every installation
adds exactly the mass in a short multiplicative interval divided by p(p−1).
This gives two explicit inequalities without an interchange of infinite sums. -/
noncomputable section
open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace PrimeGaps

theorem sum_multiples_div {p : ℕ} (hp : 0 < p) (N : ℕ) (F : Column) :
    ∑ n ∈ Icc 1 N with p ∣ n, F n = ∑ k ∈ Icc 1 (N / p), F (k * p) := by
  rw [sum_multiples hp]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le hp]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Nat.div_le_self _ _)⟩, h.2⟩⟩

namespace LocalMass
def adjust (p k : ℕ) : ℝ :=
  if p * p ∣ k then 0 else if p ∣ k then (p : ℝ) / (p - 1) else 1

def weight (P : Finset ℕ) (k : ℕ) : ℝ :=
  (∏ p ∈ P, adjust p k) / k

def total (P : Finset ℕ) (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N, weight P k

def AllPrime (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

theorem AllPrime.sub {P Q : Finset ℕ} (hp : AllPrime P) (hq : Q ⊆ P) : AllPrime Q :=
  fun p hm => hp p (hq hm)

theorem weight_nonneg {P : Finset ℕ} (hP : AllPrime P) (n : ℕ) : 0 ≤ weight P n := by
  refine div_nonneg (prod_nonneg fun p hp => ?_) (Nat.cast_nonneg n)
  have h : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
  unfold adjust
  split_ifs <;> positivity

theorem weight_mul {P : Finset ℕ} (hP : AllPrime P) {p : ℕ} (hp : p.Prime)
    (hn : p ∉ P) (k : ℕ) : weight P (k * p) = weight P k / p := by
  have he : ∏ r ∈ P, adjust r (k * p) = ∏ r ∈ P, adjust r k := by
    refine prod_congr rfl fun r hr => ?_
    have h : r.Coprime p := (hP r hr).coprime_iff_not_dvd.mpr fun h =>
      hn (((Nat.prime_dvd_prime_iff_eq (hP r hr) hp).mp h) ▸ hr)
    simp only [adjust, (h.mul_left h).dvd_mul_right, h.dvd_mul_right]
  rw [weight, he, Nat.cast_mul, div_mul_eq_div_div, weight]

theorem install_one {P : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hn : p ∉ P) (k : ℕ) :
    weight (insert p P) k - weight P k =
      ((if p ∣ k then weight P k else 0) -
      (p : ℝ) * (if p * p ∣ k then weight P k else 0)) / (p - 1 : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have e : weight (insert p P) k = adjust p k * weight P k := by
    rw [weight, prod_insert hn, mul_div_assoc, weight]
  rw [e, adjust]
  by_cases hd : p * p ∣ k
  · have hd' : p ∣ k := dvd_trans (dvd_mul_right p p) hd
    simp only [ite_eq_left hd, ite_eq_left hd']
    apply (eq_div_iff (sub_pos.mpr h).ne').mpr
    ring
  · simp only [ite_eq_right hd]
    split_ifs <;> field_simp [(sub_pos.mpr h).ne'] <;> ring

theorem install {P : Finset ℕ} (hP : AllPrime P) {p : ℕ} (hp : p.Prime)
    (hn : p ∉ P) (N : ℕ) :
    total (insert p P) N - total P N =
      (total P (N / p) - total P (N / p / p)) / ((p : ℝ) * (p - 1)) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have e : ∀ k : ℕ, weight P (k * (p * p)) = weight P k / p / p := by
    intro k
    rw [← mul_assoc, weight_mul hP hp hn, weight_mul hP hp hn]
  unfold total
  rw [← sum_sub_distrib]
  simp only [install_one hp hn, ← sum_div, sum_sub_distrib,
    ← mul_sum, ← sum_filter, sum_multiples_div hp.pos,
    sum_multiples_div (Nat.mul_pos hp.pos hp.pos), e, weight_mul hP hp hn,
    Nat.div_div_eq_div_mul]
  field_simp [sub_pos.mpr h]

theorem weight_all {P : Finset ℕ} (hP : AllPrime P) {k : ℕ} (hk : 0 < k)
    (hc : k.primeFactors ⊆ P) : weight P k = (μ k : ℝ) ^ 2 / k.totient := by
  by_cases hs : Squarefree k
  · have hμ : (μ k : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    have ep : (∏ p ∈ P, adjust p k) =
        ∏ p ∈ k.primeFactors, ((p : ℝ) / (p - 1)) := by
      rw [← prod_subset hc (f := fun p => adjust p k) (by
        intro p hp hn
        have h : ¬p ∣ k := fun he => hn (Nat.mem_primeFactors.mpr ⟨hP p hp, he, hk.ne'⟩)
        simp [adjust, h, mt (dvd_trans (dvd_mul_right p p)) h])]
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
      simp [adjust, Nat.squarefree_iff_prime_squarefree.mp hs p h, hd]
    have hu : (0 : ℝ) < k := by exact_mod_cast hk
    have ht : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
    have hv : (0 : ℝ) < ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) :=
      prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt)
    have hid := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors k)
    simp only [Nat.cast_mul, Nat.cast_prod] at hid
    have hsub : (∏ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ)) =
        ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
      refine prod_congr rfl fun p hp => ?_
      simp only [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
    rw [hsub] at hid
    rw [weight, ep, prod_div_distrib, hμ]
    field_simp
    nlinarith only [hid]
  · obtain ⟨p, hp, hd⟩ := not_forall.mp (mt Nat.squarefree_iff_prime_squarefree.mpr hs)
      |>.imp fun p h => by simpa using h
    have hm := hc (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans (dvd_mul_right p p) hd, hk.ne'⟩)
    rw [weight, prod_eq_zero hm (by simp [adjust, hd])]
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

end LocalMass
end PrimeGaps
