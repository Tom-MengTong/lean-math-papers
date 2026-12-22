import Columns
import FNCode
import FreshPrime

/-! Select the odd valuation primes from a prescribed set, then multiply
by their product. This strips the whole block in the squareclass group,
including when the rational representative is negative or nonintegral. -/
open Finset
noncomputable section
namespace FourSelmer.Local
variable {d q : ℕ} {a : ℚ}

def cut (d : ℕ) (a : ℚ) := d.primeFactors.filter fun q => padicValRat q a % 2 = 1
def strip (d : ℕ) (a : ℚ) := a * (modulus (cut d a) : ℚ)

lemma cut_sub (d : ℕ) (a : ℚ) : cut d a ⊆ d.primeFactors := filter_subset _ _

lemma cut_free (d : ℕ) (a : ℚ) : Squarefree (modulus (cut d a)) :=
  (Nat.squarefree_prod_primeFactors d).squarefree_of_dvd
    (prod_dvd_prod_of_subset _ _ id (cut_sub d a))

lemma cut_dvd (d : ℕ) (a : ℚ) : modulus (cut d a) ∣ d :=
  (prod_dvd_prod_of_subset _ _ id (cut_sub d a)).trans (Nat.prod_primeFactors_dvd d)

lemma cut_factors (d : ℕ) (a : ℚ) : (modulus (cut d a)).primeFactors = cut d a :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (cut_sub d a h)

lemma cut_member (hq : q ∈ d.primeFactors) : q ∈ cut d a ↔ padicValRat q a % 2 = 1 :=
  mem_filter.trans (and_iff_right hq)

lemma cut_ne (d : ℕ) (a : ℚ) : (modulus (cut d a) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (cut_free d a).ne_zero

lemma strip_ne (d : ℕ) (ha : a ≠ 0) : strip d a ≠ 0 := mul_ne_zero ha (cut_ne _ _)

lemma strip_pos (d : ℕ) (a : ℚ) : 0 < strip d a ↔ 0 < a :=
  mul_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (cut_free d a).ne_zero))

lemma cut_order (hq : q.Prime) :
    padicValRat q (modulus (cut d a)) = if q ∈ cut d a then 1 else 0 := by
  rw [Family.val_sign q (.inl rfl),Nat.multiplicity_eq_factorization hq]
  have e := cut_factors d a
  split
  next g =>
    rw [Nat.factorization_eq_one_of_squarefree (cut_free d a) hq
      (Nat.mem_primeFactors.mp (e.symm ▸ g : q ∈ (modulus (cut d a)).primeFactors)).2.1,Int.natCast_one]
  next g =>
    have hn : ¬q ∣ modulus (cut d a) := fun hv => g (by rw [←e];exact Nat.mem_primeFactors.mpr ⟨hq,hv,(cut_free d a).ne_zero⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,Int.natCast_zero]

lemma strip_inside (ha : a ≠ 0) (hq : q ∈ d.primeFactors) :
    padicValRat q (strip d a) % 2 = 0 := by
  have hp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hp⟩
  rw [strip,padicValRat.mul ha (cut_ne _ _),cut_order hp]
  simp only [cut_member hq]
  split <;> omega

lemma strip_outside (ha : a ≠ 0) (hq : q.Prime) (h : ¬ q ∣ d) :
    padicValRat q (strip d a) = padicValRat q a := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : q ∉ cut d a := fun t => h (Nat.mem_primeFactors.mp (cut_sub d a t)).2.1
  rw [strip,padicValRat.mul ha (cut_ne _ _),cut_order hq,ite_eq_right hn,add_zero]

#print axioms strip_inside
#print axioms strip_outside
end FourSelmer.Local
