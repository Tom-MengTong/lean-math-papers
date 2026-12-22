import ITValue
import ITPrime

/-! The set of labels of the actual chart is intrinsic. In particular,
changing greedy bases cannot change the size or the radical. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Pick
variable {m : List ℕ} {p N t n h : ℕ} {Q : Finset ℕ} {d : Frame (n+1)}
  (H : Pool8 h Q) (hm : m ∈ tuples (n+1) Q) (s : Squarefree N) (ht : N.primeFactors.card = t)
  (a : Aligned t p N m d)

lemma addresses_eq (x : Space d.a d.b) :
    addresses t N m d x =
      (primes m (supportsOf t N m d x).1, primes m (supportsOf t N m d x).2) := rfl

include H hm s ht a

theorem Aligned.label_ok (x : Space d.a d.b) :
    admissibleLabel p N (twist m) (addresses t N m d x) := by
  obtain ⟨b,c,z⟩ := a.sets_ok s ht x
  have e : (twist m).primeFactors = m.toFinset := factors_eq (H.in_tuple hm)
  exact ⟨label_pos e b,label_pos e c,(label_sum (pairwise_distinct H.basic hm) c).trans z⟩

theorem Aligned.label_inj : Function.Injective (addresses t N m d) := by
  have nd := pairwise_distinct H.basic hm
  let back (L : LabelPair) : LabelPair := (positionsOf m L.1,positionsOf m L.2)
  have e (x : Space d.a d.b) : back (addresses t N m d x) = supportsOf t N m d x := by
    obtain ⟨b,c,_⟩ := a.sets_ok s ht x
    exact Prod.ext (positions_primes nd (b.trans (filter_subset _ _)))
      (positions_primes nd (c.trans (filter_subset _ _)))
  intro x y r
  exact a.sets_inj ((e x).symm.trans ((congrArg back r).trans (e y)))

theorem Aligned.label_onto {L : LabelPair} (v : admissibleLabel p N (twist m) L) :
    ∃ x, addresses t N m d x = L := by
  have e : (twist m).primeFactors = m.toFinset := factors_eq (H.in_tuple hm)
  obtain ⟨b,u⟩ := positions_pos e v.1
  obtain ⟨c,w⟩ := positions_pos e v.2.1
  have y := label_sum (pairwise_distinct H.basic hm) c
  rw [w,v.2.2] at y
  have ok : admissibleSets p N m (positionsOf m L.1,positionsOf m L.2) :=
    ⟨b,c,y.symm⟩
  obtain ⟨x,r⟩ := a.sets_onto s ht ((mem_tuples _ _ _).mp hm).1 ok
  refine ⟨x,?_⟩
  rw [addresses_eq,r]
  exact Prod.ext u w

def addressEquiv : Space d.a d.b ≃ {L // admissibleLabel p N (twist m) L} :=
  Equiv.ofBijective
    (fun x => ⟨addresses t N m d x,Aligned.label_ok H hm s ht a x⟩)
    ⟨fun _ _ e => Aligned.label_inj H hm s ht a (congrArg Subtype.val e), by
      rintro ⟨L,v⟩
      obtain ⟨x,r⟩ := Aligned.label_onto H hm s ht a v
      exact ⟨x,Subtype.ext r⟩⟩

#print axioms addressEquiv
end FourSelmer.Pick
