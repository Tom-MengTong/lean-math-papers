import ByEntries
import OrderedColumns

/-! Compare the two index conventions. The stored column uses only the
ordinal of a factor. The row-space calculation indexes by the prime
itself and extends the vector by zero. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {t U : ℕ} {m : List ℕ} {A B : Finset ℕ}

def pad {t : ℕ} (v : Bits (Fin t)) : Vec := fun i => if e : i < t then v ⟨i,e⟩ else 0
def cols (t U : ℕ) (m : List ℕ) (j : ℕ) := pad (bitsAt t U (entry m j))

lemma pick_col (hf : Squarefree U) (ht : U.primeFactors.card = t)
    (m : List ℕ) (j : ℕ) (i : Fin t) :
    indexedColumn U m j ((sorted hf ht).s i) = cols t U m j i.val := by
  have he : (sorted hf ht).s i ∈ U.primeFactors := by
    rw [←(sorted hf ht).full]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [indexedColumn,column,ite_eq_left he,cols,bits_eq hf ht,pad,dite_eq_left i.isLt]
  rfl

lemma sum_iff (hf : Squarefree U) (ht : U.primeFactors.card = t)
    (m : List ℕ) (A B : Finset ℕ) :
    (∑ i ∈ A, indexedColumn U m i) = ∑ i ∈ B, indexedColumn U m i ↔
    (∑ i ∈ A, cols t U m i) = ∑ i ∈ B, cols t U m i := by
  constructor
  · intro e
    funext k
    rw [Finset.sum_apply,Finset.sum_apply]
    by_cases h : k < t
    · have H := congrFun e ((sorted hf ht).s ⟨k,h⟩)
      rw [Finset.sum_apply,Finset.sum_apply] at H
      simpa only [pick_col hf ht] using H
    · simp [cols,pad,h]
  · intro e
    funext s
    rw [Finset.sum_apply,Finset.sum_apply]
    by_cases h : s ∈ U.primeFactors
    · rw [←(sorted hf ht).full] at h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have H := congrFun e i.val
      rw [Finset.sum_apply,Finset.sum_apply] at H
      simpa only [pick_col hf ht] using H
    · simp [indexedColumn,column,h]

lemma earlier_iff (hf : Squarefree U) (ht : U.primeFactors.card = t)
    (m : List ℕ) (H : Finset ℕ) (i : ℕ) :
    Earlier (indexedColumn U m) H i ↔ Earlier (cols t U m) H i := by
  have h (T : Finset ℕ) :
      (∑ j ∈ T, indexedColumn U m j) = indexedColumn U m i ↔
      (∑ j ∈ T, cols t U m j) = cols t U m i := by
    simpa only [sum_singleton] using sum_iff hf ht m T {i}
  simp only [Earlier,h]

def piv (t U : ℕ) (m : List ℕ) :=
  (pivots_exist (cols t U m) (positivePositions U m)).choose

lemma piv_ok (t U : ℕ) (m : List ℕ) :
    Pivots (cols t U m) (positivePositions U m) (piv t U m) :=
  (pivots_exist _ _).choose_spec

lemma piv_actual (hf : Squarefree U) (ht : U.primeFactors.card = t) (m : List ℕ) :
    Pivots (indexedColumn U m) (positivePositions U m) (piv t U m) := by
  have d := piv_ok t U m
  exact ⟨d.sub,fun i hi => mt (earlier_iff hf ht m _ i).mp (d.keep i hi),
    fun i hi hn => (earlier_iff hf ht m _ i).mpr (d.skip i hi hn)⟩

lemma piv_size (hf : Squarefree U) (ht : U.primeFactors.card = t)
    (hn : U.primeFactors.Nonempty) (hs : Spans U m) :
    (piv t U m).card = t-1 := by
  obtain ⟨H,⟨h1,h2,_⟩,_⟩ := ordered_basis hn hs
  rw [(piv_actual hf ht m).unique h1,h2,ht]

lemma sum_bits (h : ∑ i ∈ A, cols t U m i = 0) :
    ∑ i ∈ A, bitsAt t U (entry m i) = 0 := by
  funext i
  have E := congrFun h i.val
  rw [Finset.sum_apply] at E ⊢
  simpa only [cols,pad,dite_eq_left i.isLt,Pi.zero_apply] using E

#print axioms piv_size
#print axioms sum_bits
end
end FourSelmer.Pick
