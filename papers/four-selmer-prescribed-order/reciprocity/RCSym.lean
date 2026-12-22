import RCLocal

/-! Reciprocity and alternation for the two internal blocks, without
a pairing comparison theorem. Both branches and both rational points
may be chosen independently. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {h n A : ℕ} {Q I J : Finset ℕ} {m : List ℕ}

theorem exchange_sign (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset)
    (a : Point (modulus I)) (c : Point (modulus J)) (he : a.N = c.N)
    (b d : Choices) : a.product b (modulus J) = c.product d (modulus I) := by
  have ha := allowed H hm hi
  have hc := allowed H hm hj
  have ht := nonzero a c
  have t : a.product b (modulus J) * c.product d (modulus I) = 1 := by
    unfold Point.product
    rw [←finprod_mul_distrib (a.finite b hc.nz) (c.finite d ha.nz)]
    simp_rw [place H hm hi hj a c he b d]
    rw [finprod_mul_distrib (finite ht hc.nz) (finite ht ha.nz),law hc ht,law ha ht,one_mul]
  calc
    _ = a.product b (modulus J) * (c.product d (modulus I) * c.product d (modulus I)) := by
      rw [c.product_square d ha.nz,mul_one]
    _ = _ := by rw [←mul_assoc,t,one_mul]

lemma alternating (a : Point A) (b : Choices) (ha : A ≠ 0) :
    a.product b A = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro p
  by_cases h : SplitAt A p
  · let : Fact p.Prime := ⟨h.1⟩
    have he := root_field b h
    rw [Point.symbol,dite_eq_left h]
    exact H_square_right (a.val_ne he) (Nat.cast_ne_zero.mpr ha) ⟨_,by rw [←sq,he]⟩
  rw [Point.symbol,dite_eq_right h]

theorem independent (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset)
    (a a' : Point (modulus I)) (c : Point (modulus J))
    (he : a.N = c.N) (he' : a'.N = c.N) (b b' : Choices) :
    a.product b (modulus J) = a'.product b' (modulus J) :=
  (exchange_sign H hm hi hj a c he b choices).trans
    (exchange_sign H hm hi hj a' c he' b' choices).symm

#print axioms exchange_sign
#print axioms alternating
#print axioms independent
end FourSelmer.Place.Recip
