import NRBlend

/-! An involution on representatives of the finite residue labels.
No equidistribution of signs at individual primes is needed. -/
open Finset FourSelmer.Sieve FourSelmer.Change
noncomputable section
open scoped Classical
namespace FourSelmer.Reflection

variable {B : ℕ}
def arena (B : ℕ) := (box (4*B)).filter (fun n => n.Coprime B)

lemma arena_info (L : Level B) {n : ℕ} (h : n ∈ arena B) :
    n.Coprime B ∧ 0 < n ∧ n < 4*B := by
  obtain ⟨t,v⟩ := mem_filter.mp h
  obtain ⟨u,w⟩ := mem_Icc.mp t
  refine ⟨v,u,w.lt_of_ne ?_⟩
  intro hne
  subst n
  have y : B ∣ 1 := (Nat.dvd_gcd (dvd_mul_left B 4) (dvd_refl B)).trans (dvd_of_eq v)
  exact (by decide : ¬ 2 ∣ 1) (L.even.trans y)

lemma reflect (L : Level B) {n : ℕ} (h : n ∈ arena B) :
    4*B-n ∈ arena B := by
  obtain ⟨u,v,w⟩ := arena_info L h
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have i := Nat.gcd_dvd_left (4*B-n) B
  have j := Nat.gcd_dvd_right (4*B-n) B
  have k : (4*B-n).gcd B ∣ n := by
    have z := Nat.dvd_sub ((j.trans (dvd_mul_left B 4))) i
    rwa [Nat.sub_sub_self w.le] at z
  exact (Nat.dvd_gcd k j).trans (dvd_of_eq u)

lemma unpack (L : Level B) (f : Index → ℝ) :
    ∑ i ∈ cells B, Sieve.weight B i * f i =
    ∑ s : Bool, ∑ d ∈ B.divisors,
      ∑ n ∈ arena B, (1/(↑(4*B:ℕ):ℝ)/d)*f (s,d,key B n) := by
  rw [cells,Finset.sum_product]
  refine sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_product]
  refine sum_congr rfl (fun d _ => ?_)
  simp only [Sieve.weight,units,a,density,block_sum,Finset.sum_div,Finset.sum_mul]
  rw [sum_comm,arena,sum_filter]
  refine sum_congr rfl (fun n _ => ?_)
  by_cases u : n.Coprime B
  · rw [ite_eq_left u,Finset.sum_eq_single_of_mem (key B n) (label_hit L u)]
    · rw [ite_eq_left (show hit B (key B n) n from ⟨u,rfl⟩)]
    intro j _ v
    simp [hit,Ne.symm v]
  simp [hit,u]

def signal (b : Parity) (i : Index) : ℝ := if b i then -1 else 1

theorem balanced (L : Level B) (b : Parity)
    (h : ∀ d ∈ B.divisors, ∀ s : Bool, ∀ n ∈ arena B,
      b (s,d,key B n) ≠ b (!s,d,key B (4*B-n))) : ratio B b = 1/2 := by
  let f := fun (d : ℕ) (s : Bool) (n : ℕ) =>
    (1/(↑(4*B:ℕ):ℝ)/d) * signal b (s,d,key B n)
  have c (d : ℕ) (v : d ∈ B.divisors) (s : Bool) :
      ∑ n ∈ arena B, f d s n = - ∑ n ∈ arena B, f d (!s) n := by
    rw [← sum_neg_distrib]
    refine sum_nbij' (fun n => 4*B-n) (fun n => 4*B-n)
      (fun _ t => reflect L t) (fun _ t => reflect L t)
      (fun _ t => Nat.sub_sub_self (arena_info L t).2.2.le)
      (fun _ t => Nat.sub_sub_self (arena_info L t).2.2.le) ?_
    intro n w
    have u := h d v s n w
    unfold f signal
    split_ifs <;> simp_all
  have z : ∑ i ∈ cells B, Sieve.weight B i * signal b i = 0 := by
    rw [unpack L, Fintype.sum_bool,←sum_add_distrib]
    apply sum_eq_zero
    intro d v
    exact eq_neg_iff_add_eq_zero.mp (c d v true)
  have k (i : Index) : Sieve.weight B i * signal b i =
      2 * evenWeight B b i - Sieve.weight B i := by
    cases e : b i <;> simp [signal,evenWeight,e];ring
  simp only [k,sum_sub_distrib,← Finset.mul_sum] at z
  rw [ratio,div_eq_iff (mass_pos L).ne',mass]
  linarith

#print axioms balanced
end FourSelmer.Reflection
