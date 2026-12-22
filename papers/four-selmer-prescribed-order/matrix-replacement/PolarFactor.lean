import PolarBranch

/-! The square class of the comparison integer is supported on 2A,
uniformly in both triples and all choices of signed branches. -/
namespace FourSelmer.Short.Polar
open Finset
variable {A U p : ℕ} {d d' : Local A U} (a : Reduced d) (b : Reduced d')
  {s : ℤ} (d₀ : Local A U)

def markedSet := U.primeFactors.filter fun p => index a d₀ p = 1
def mark := ∏ p ∈ markedSet a d₀, p
lemma mark_dvd : mark a d₀ ∣ U :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd U)

lemma mark_order (hp : p ∈ U.primeFactors) :
    (mark a d₀).factorization p = index a d₀ p := by
  have h1 : (mark a d₀).primeFactors = markedSet a d₀ :=
    Nat.primeFactors_prod fun _ hs => Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
  have hf := d.freeU.squarefree_of_dvd (mark_dvd a d₀)
  have h2 : p ∈ (mark a d₀).primeFactors ↔ index a d₀ p = 1 := by
    rw [h1,markedSet,mem_filter]
    exact and_iff_right hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rcases alternative a d₀ hp with h|h
  · rw [h.1]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact zero_ne_one (h.1.symm.trans (h2.mp (Nat.mem_primeFactors.mpr ⟨pp,hdiv,hf.ne_zero⟩)))
  · rw [h.1]
    exact Nat.factorization_eq_one_of_squarefree hf pp
      (Nat.dvd_of_mem_primeFactors (h2.mpr h.1))

def weight (s : ℤ) := (L a b s).natAbs * U * mark a d₀ * mark b d₀
lemma weight_ne (hl : L a b s ≠ 0) : weight a b d₀ s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hl) d.freeU.ne_zero)
    (d.freeU.squarefree_of_dvd (mark_dvd a d₀)).ne_zero)
    (d.freeU.squarefree_of_dvd (mark_dvd b d₀)).ne_zero

theorem even (hs : s^2 = 1) (hl : L a b s ≠ 0)
    (hp : Nat.Prime p) (ha : ¬ p ∣ 2*A) :
    (weight a b d₀ s).factorization p % 2 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm := (d.freeU.squarefree_of_dvd (mark_dvd a d₀)).ne_zero
  have hm' := (d.freeU.squarefree_of_dvd (mark_dvd b d₀)).ne_zero
  have h0 := Int.natAbs_ne_zero.mpr hl
  have h1 := mul_ne_zero h0 d.freeU.ne_zero
  rw [weight,Nat.factorization_mul (mul_ne_zero h1 hm) hm',Nat.factorization_mul h1 hm,
    Nat.factorization_mul h0 d.freeU.ne_zero,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply]
  by_cases hu : p ∣ U
  · have hpu := Nat.mem_primeFactors.mpr ⟨hp,hu,d.freeU.ne_zero⟩
    rw [mark_order a d₀ hpu,mark_order b d₀ hpu]
    exact marked a b d₀ hs hpu hl
  · rw [Nat.factorization_eq_zero_of_not_dvd hu,Nat.factorization_eq_zero_of_not_dvd
      (show ¬p ∣ mark a d₀ from fun h => hu (h.trans (mark_dvd a d₀))),
      Nat.factorization_eq_zero_of_not_dvd
      (show ¬p ∣ mark b d₀ from fun h => hu (h.trans (mark_dvd b d₀))),
      add_zero,add_zero,add_zero]
    exact ordinary a b hs (fun h => ha (dvd_mul_of_dvd_left h _))
      (fun h => ha (dvd_mul_of_dvd_right h _)) hu hl

#print axioms even
end FourSelmer.Short.Polar
