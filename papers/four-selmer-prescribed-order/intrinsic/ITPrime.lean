import CVSupports
import PrimeSupport

/-! The label conditions on sets of primes. No ordering, selected pivot
or short norm solution is part of the definition. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Pick

def positiveLabel (p D : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ D.primeFactors ∧ ∀ q ∈ I, jacobiSym (p:ℤ) q = 1

def admissibleLabel (p N D : ℕ) (S : Finset ℕ × Finset ℕ) : Prop :=
  positiveLabel p D S.1 ∧ positiveLabel N D S.2 ∧
    ∑ q ∈ S.2, column N.primeFactors q = 0

def positionsOf (m : List ℕ) (I : Finset ℕ) :=
  (range m.length).filter fun i => entry m i ∈ I

variable {m : List ℕ} {p D N t n h : ℕ} {I A Q : Finset ℕ} {d : Frame (n+1)}

lemma positions_primes (nd : m.Nodup) (a : A ⊆ range m.length) :
    positionsOf m (primes m A) = A := by
  ext i
  simp only [positionsOf,mem_filter,primes,mem_image]
  constructor
  · rintro ⟨hi,j,hj,e⟩
    have he := inj_entry nd (Subset.rfl : range m.length ⊆ range m.length) (a hj) hi e
    exact he ▸ hj
  exact fun hi => ⟨a hi,i,hi,rfl⟩

lemma primes_positions (s : I ⊆ m.toFinset) : primes m (positionsOf m I) = I := by
  ext q
  constructor
  · intro hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hi).2
  intro hq
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (s hq))
  have eq : entry m i = q := by rw [entry,dite_eq_left hi,e]
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,eq.symm ▸ hq⟩,eq⟩

lemma positions_pos (r : D.primeFactors = m.toFinset) (a : positiveLabel p D I) :
    positionsOf m I ⊆ positivePositions p m ∧ primes m (positionsOf m I) = I := by
  refine ⟨?_,primes_positions (a.1.trans r.subset)⟩
  intro i hi
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,a.2 _ hq⟩

lemma label_pos (r : D.primeFactors = m.toFinset) (a : A ⊆ positivePositions p m) :
    positiveLabel p D (primes m A) :=
  ⟨(supported_on (a.trans (filter_subset _ _))).trans r.symm.subset,positive_on a⟩

lemma label_sum (nd : m.Nodup) (a : A ⊆ positivePositions N m) :
    ∑ q ∈ primes m A, column N.primeFactors q = ∑ i ∈ A, indexedColumn N m i := by
  rw [primes,sum_image (inj_entry nd (a.trans (filter_subset _ _)))]
  rfl

#print axioms positions_primes
#print axioms positions_pos
#print axioms label_sum
end FourSelmer.Pick
