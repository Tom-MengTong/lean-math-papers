import Products
import Mathlib.Data.List.Permutation

/-! Every admissible product is counted exactly i! times. This permits
an exact change of finite measure, without asymptotics in i. -/

open Finset
namespace FourSelmer
noncomputable section

def twist (l : List ℕ) := modulus l.toFinset
def twists (i : ℕ) (Q : Finset ℕ) := (tuples i Q).image twist

variable {Z i : ℕ} {Q : Finset ℕ} {l l' : List ℕ}

theorem primeFactors_twist (hq : Pool Z Q) (hl : l ∈ tuples i Q) :
    (twist l).primeFactors = l.toFinset :=
  Nat.primeFactors_prod fun _ h => (hq _ (((mem_tuples _ _ _).mp hl).2.1 _
    (List.mem_toFinset.mp h))).1

theorem perm_tuple (hq : Pool Z Q) (hl : l ∈ tuples i Q) (he : l.Perm l') :
    l' ∈ tuples i Q := by
  obtain ⟨hlen,hm,hp⟩ := (mem_tuples _ _ _).mp hl
  let R := fun p q : ℕ => p ∈ Q ∧ q ∈ Q ∧ Edge p q
  have hs : ∀ {p q}, R p q → R q p := by
    rintro p q ⟨h₁,h₂,h⟩
    refine ⟨h₂,h₁,?_⟩
    have hq' := (hq q h₂).2.1
    unfold Edge
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (hq p h₁).2.1
      (Nat.odd_iff.mpr (by omega : q%2 = 1))]
    exact h
  have hR : l.Pairwise R :=
    List.Pairwise.imp_of_mem (fun {p q} a b e => ⟨hm p a,hm q b,e⟩) hp
  exact (mem_tuples _ _ _).mpr ⟨he.length_eq.symm.trans hlen,
    fun p h => hm p (he.symm.subset h),(hR.perm he hs).imp (fun h => h.2.2)⟩

theorem twist_fibre (hq : Pool Z Q) {d : ℕ} (hd : d ∈ twists i Q) :
    ((tuples i Q).filter fun l => twist l = d).card = i.factorial := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
  have hnd := pairwise_distinct hq hl
  have he : ((tuples i Q).filter fun m => twist m = twist l) =
      l.permutations.toFinset := by
    ext m
    rw [mem_filter,List.mem_toFinset,List.mem_permutations]
    constructor
    · rintro ⟨hm,he⟩
      refine List.perm_of_nodup_nodup_toFinset_eq (pairwise_distinct hq hm) hnd ?_
      rw [← primeFactors_twist hq hm,he,primeFactors_twist hq hl]
    · intro h
      exact ⟨perm_tuple hq hl h.symm,congrArg modulus (List.toFinset_eq_of_perm _ _ h)⟩
  rw [he,List.toFinset_card_of_nodup (List.nodup_permutations _ hnd),
    List.length_permutations,((mem_tuples _ _ _).mp hl).1]

theorem twist_sum (hq : Pool Z Q) (i : ℕ) (w : ℕ → ℝ) :
    ∑ l ∈ tuples i Q, w (twist l) = i.factorial * ∑ d ∈ twists i Q, w d := by
  have hm : ∀ l ∈ tuples i Q, twist l ∈ twists i Q := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to' hm w,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_const,nsmul_eq_mul,twist_fibre hq hd]

theorem twist_card (hq : Pool Z Q) (i : ℕ) :
    count i Q = i.factorial * ((twists i Q).card:ℝ) := by
  simpa [count] using twist_sum hq i (fun _ => 1)

#print axioms twist_fibre
#print axioms twist_sum
end
end FourSelmer
