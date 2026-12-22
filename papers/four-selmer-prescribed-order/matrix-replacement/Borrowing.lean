import PaddedColumn

/-! Complete a selected set of free positions inside the pivot set.
The choice uses only those columns and the pivot columns. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {t U V : ℕ} {m w : List ℕ} {A B : Finset ℕ}

def free (t U : ℕ) (m : List ℕ) := positivePositions U m \ piv t U m
def borrow (t U : ℕ) (m : List ℕ) (A : Finset ℕ) :=
  if e : ∃ T ⊆ piv t U m, ∑ j ∈ T, cols t U m j = ∑ j ∈ A, cols t U m j
  then e.choose else ∅

lemma borrow_sub (t U : ℕ) (m : List ℕ) (A : Finset ℕ) :
    borrow t U m A ⊆ piv t U m := by
  unfold borrow
  split
  · next h => exact h.choose_spec.1
  · exact empty_subset _

lemma borrow_sum (ha : A ⊆ free t U m) :
    ∑ j ∈ borrow t U m A, cols t U m j = ∑ j ∈ A, cols t U m j := by
  have h : ∑ j ∈ A, cols t U m j ∈ expansions (cols t U m) (piv t U m) := by
    rw [(piv_ok _ _ _).span]
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span
      ⟨i,(mem_sdiff.mp (ha hi)).1,rfl⟩
  change ∃ T ⊆ piv t U m, ∑ j ∈ T, cols t U m j = ∑ j ∈ A, cols t U m j at h
  rw [borrow,dite_eq_left h]
  exact h.choose_spec.2

lemma borrow_eq (ha : A ⊆ free t U m) (hb : B ⊆ piv t U m)
    (he : ∑ i ∈ B, cols t U m i = ∑ i ∈ A, cols t U m i) :
    borrow t U m A = B :=
  (piv_ok _ _ _).sum_unique (borrow_sub _ _ _ _) hb ((borrow_sum ha).trans he.symm)

@[simp] lemma borrow_empty (t U : ℕ) (m : List ℕ) : borrow t U m ∅ = ∅ :=
  borrow_eq (empty_subset _) (empty_subset _) rfl

lemma borrow_disjoint (ha : A ⊆ free t U m) : Disjoint A (borrow t U m A) :=
  disjoint_left.mpr fun _ hi he => (mem_sdiff.mp (ha hi)).2 (borrow_sub _ _ _ _ he)

def completed (t U : ℕ) (m : List ℕ) (A : Finset ℕ) := A ∪ borrow t U m A

lemma completed_ok (ha : A ⊆ free t U m) :
    Relation (cols t U m) (positivePositions U m) (completed t U m A) :=
  ⟨union_subset (ha.trans sdiff_subset) ((borrow_sub _ _ _ _).trans (piv_ok _ _ _).sub),
    by rw [completed,sum_union (borrow_disjoint ha),borrow_sum ha,double_zero]⟩

lemma completed_bits (ha : A ⊆ free t U m) :
    ∑ i ∈ completed t U m A, bitsAt t U (entry m i) = 0 :=
  sum_bits (completed_ok ha).2

lemma borrow_transfer (ha : A ⊆ free t U m) (hb : A ⊆ free t V w)
    (hp : piv t U m = piv t V w)
    (hh : ∀ j ∈ piv t U m, cols t U m j = cols t V w j)
    (hs : ∀ j ∈ A, cols t U m j = cols t V w j) :
    borrow t U m A = borrow t V w A := by
  have h1 : borrow t V w A ⊆ piv t U m := hp.symm ▸ borrow_sub _ _ _ _
  apply borrow_eq ha h1
  rw [sum_congr rfl (fun j hj => hh j (h1 hj)),borrow_sum hb,sum_congr (s₁:=A) rfl hs]

lemma borrow_xor (ha : A ⊆ free t U m) (hb : B ⊆ free t U m) :
    borrow t U m (xorSet A B) = xorSet (borrow t U m A) (borrow t U m B) := by
  apply borrow_eq (A:=xorSet A B) (B:=xorSet (borrow t U m A) (borrow t U m B)) (union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb))
    (union_subset (sdiff_subset.trans (borrow_sub _ _ _ _))
      (sdiff_subset.trans (borrow_sub _ _ _ _)))
  rw [xor_sum,xor_sum,borrow_sum ha,borrow_sum hb]

#print axioms completed_bits
#print axioms borrow_transfer
#print axioms borrow_xor
end
end FourSelmer.Pick
