import CVXor
/-! Coordinate supports are a bijection onto the pairs of sets in (L).
Sets are indexed by positions of the distinct primes of the actual tuple.
The zero column sum is the original one, indexed by the primes dividing N. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Pick
variable {n p N t : ℕ} {l k : ℤ} {m : List ℕ} {d : Frame (n+1)}

def admissibleSets (p N : ℕ) (m : List ℕ) (S : Finset ℕ × Finset ℕ) : Prop :=
  S.1 ⊆ positivePositions p m ∧
  S.2 ⊆ positivePositions N m ∧ ∑ i ∈ S.2, indexedColumn N m i = 0

def supportsOf (t N : ℕ) (m : List ℕ) (d : Frame (n+1)) (x : Space d.a d.b) :
    Finset ℕ × Finset ℕ :=
  (physical (piv t N m) d.left x.1,
    completed t N m (physical (piv t N m) d.right x.2))

lemma sets_iff {S : Finset ℕ × Finset ℕ} (hf : Squarefree N) (ht : N.primeFactors.card = t) :
    admissibleSets p N m S ↔ S.1 ⊆ positivePositions p m ∧
      Relation (cols t N m) (positivePositions N m) S.2 := by
  simp only [admissibleSets,Relation]
  have h := sum_iff hf ht m S.2 ∅
  rw [sum_empty,sum_empty] at h
  rw [h]

lemma Aligned.sets_ok (a : Aligned t p N m d) (hf : Squarefree N)
    (ht : N.primeFactors.card = t) (x : Space d.a d.b) :
    admissibleSets p N m (supportsOf t N m d x) :=
  (sets_iff hf ht).mpr ⟨a.w_sub x.1,completed_ok (a.y_sub x.2)⟩

lemma Aligned.sets_inj (a : Aligned t p N m d) :
    Function.Injective (supportsOf t N m d) := by
  rintro ⟨x,y⟩ ⟨v,w⟩ h
  simp only [supportsOf,Prod.mk.injEq] at h
  have hy := congrArg (fun L => L \ piv t N m) h.2
  rw [recover_free (a.y_sub y),recover_free (a.y_sub w)] at hy
  rw [physical_inj _ _ h.1,physical_inj _ _ hy]

lemma Aligned.sets_onto (a : Aligned t p N m d) (hf : Squarefree N)
    (ht : N.primeFactors.card = t) (hl : m.length = n+1)
    {S : Finset ℕ × Finset ℕ} (h : admissibleSets p N m S) :
    ∃ x, supportsOf t N m d x = S := by
  obtain ⟨hw,hy⟩ := (sets_iff hf ht).mp h
  obtain ⟨x,hx,_⟩ := w_complete a hl hw
  obtain ⟨y,he,_⟩ := y_complete a hl hy
  exact ⟨(x,y),Prod.ext hx he⟩

#print axioms Aligned.sets_ok
#print axioms Aligned.sets_inj
#print axioms Aligned.sets_onto
end FourSelmer.Pick
