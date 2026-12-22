import AwayPrime

/-! Assemble the correction and denominator by exact finite products.
No convergence assumption on an infinite Euler product is used. -/
open Finset FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {A U p q : ℕ} {d : Short.Local A U} (a : Reduced d) (b : Choices)
  {S : Finset ℕ}

def awaySet : Finset ℕ := U.primeFactors ∪ a.z.primeFactors

lemma marked_in : markedSet a d ⊆ awaySet a :=
  (filter_subset _ _).trans subset_union_left

lemma mult_out (hp : p ∉ awaySet a) : mult a q p = 1 := by
  have hn : p ∉ markedSet a d := fun h => hp (marked_in a h)
  have hv : a.z.factorization p = 0 := by
    by_contra he
    exact hp (mem_union_right _ (by rwa [←Nat.support_factorization,Finsupp.mem_support_iff]))
  rw [mult,ite_eq_right hn,hv,pow_zero,one_mul]

lemma mult_prod (q : ℕ) (hs : awaySet a ⊆ S) :
    ∏ p ∈ S, mult a q p = jac q (mark a d) * jac q a.z := by
  have hw : S.filter (fun p => p ∈ markedSet a d) = markedSet a d := by
    ext p
    rw [mem_filter,and_iff_right_of_imp (fun hp => hs (marked_in a hp))]
  have he : a.z = ∏ p ∈ a.z.primeFactors, p^a.z.factorization p :=
    (Nat.prod_factorization_pow_eq_self a.pos.ne').symm.trans (Nat.prod_factorization_eq_prod_primeFactors _)
  unfold mult
  rw [prod_mul_distrib,←prod_filter,hw]
  congr 1
  · change _ = jacHom q (∏ p ∈ markedSet a d, p)
    rw [map_prod]
    rfl
  · change _ = jacHom q a.z
    conv_rhs => rw [he,map_prod]
    have hs' : a.z.primeFactors ⊆ S := subset_union_right.trans hs
    rw [← prod_subset hs' (f:=fun p => jac q p ^ a.z.factorization p)
      (fun p _ hp => by
        rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at hp
        rw [hp,pow_zero])]
    apply prod_congr rfl
    intro p _
    rw [map_pow]
    rfl

lemma factor_out (hb : d.r = b.atPrime A) (hq : q % 4 = 1) (pq : q.Prime)
    (h₂ : jac q 2 = 1) (hp : p ∉ insert q (awaySet a)) :
    factor a b q p = 1 := by
  rw [mem_insert,not_or] at hp
  rw [away a b hb hq pq h₂ hp.1,mult_out a hp.2]

theorem T_factor (hb : d.r = b.atPrime A) (hq : q % 4 = 1) (pq : q.Prime)
    (h₂ : jac q 2 = 1) (hu : ¬q ∣ U) (hz : ¬q ∣ a.z) :
    T a b q = factor a b q q * (jac q (mark a d) * jac q a.z) := by
  have hn : q ∉ awaySet a := by
    rw [awaySet,mem_union,not_or]
    exact ⟨fun h => hu (Nat.dvd_of_mem_primeFactors h),fun h => hz (Nat.dvd_of_mem_primeFactors h)⟩
  rw [T,finprod_eq_prod_of_mulSupport_subset _ (s:=insert q (awaySet a)) (fun p h =>
    Classical.byContradiction fun hp => h (factor_out a b hb hq pq h₂ hp)),prod_insert hn,←mult_prod a q (Subset.refl _)]
  congr 1
  exact prod_congr rfl fun p hp => away a b hb hq pq h₂ (fun e => hn (e ▸ hp))

#print axioms T_factor
end
end FourSelmer.Place
