import PivotSize
import Columns

/-! Identify the abstract greedy rule with the actual ordered list of
Jacobi columns. Count all kernel supports by the free coordinates. -/
open Finset
namespace FourSelmer
noncomputable section

variable {v : ℕ → Vec} {J H K : Finset ℕ}

theorem Pivots.unique (h : Pivots v J H) (k : Pivots v J K) : H = K := by
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    constructor
    · intro hi
      by_contra hn
      obtain ⟨T,ht,hl,hs⟩ := k.skip _ (h.sub hi) hn
      exact h.keep _ hi ⟨T,fun j hj => (ih j (hl j hj)).mpr (ht hj),hl,hs⟩
    · intro hi
      by_contra hn
      obtain ⟨T,ht,hl,hs⟩ := h.skip _ (k.sub hi) hn
      exact k.keep _ hi ⟨T,fun j hj => (ih j (hl j hj)).mp (ht hj),hl,hs⟩

def supports (v : ℕ → Vec) (J : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact J.powerset.filter (Relation v J)

theorem Pivots.count (h : Pivots v J H) :
    (supports v J).card = 2^(J.card-H.card) := by
  classical
  have he : (supports v J).card = (J \ H).powerset.card := by
    refine card_bij (fun T _ => T \ H) ?_ ?_ ?_
    · intro T ht
      have hs := mem_powerset.mp (mem_filter.mp ht).1
      exact mem_powerset.mpr (sdiff_subset_sdiff hs (Subset.refl _))
    · intro A ha B hb eq
      exact h.completion_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 eq
    · intro T ht
      obtain ⟨A,⟨ha,he⟩,_⟩ := h.completion (mem_powerset.mp ht)
      exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha⟩,he⟩
  rw [he,card_powerset,card_sdiff_of_subset h.sub]

def entry (l : List ℕ) (i : ℕ) := if hi : i < l.length then l[i] else 0

def positivePositions (n : ℕ) (l : List ℕ) :=
  (range l.length).filter fun i => jacobiSym (n:ℤ) (entry l i) = 1

def indexedColumn (n : ℕ) (l : List ℕ) (i : ℕ) :=
  column n.primeFactors (entry l i)

theorem indexed_image (n : ℕ) (l : List ℕ) :
    indexedColumn n l '' (positivePositions n l : Set ℕ) = selected n l := by
  ext w
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    refine ⟨entry l i,?_,h,rfl⟩
    rw [entry,dite_eq_left (mem_range.mp hi)]
    exact List.getElem_mem _
  · rintro ⟨q,hq,h,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
    have he : entry l i = l[i] := dite_eq_left hi
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,?_⟩
    · rw [he]
      exact h
    · rw [indexedColumn,he]

theorem ordered_basis {n : ℕ} {l : List ℕ} (hn : n.primeFactors.Nonempty)
    (hs : Spans n l) :
    let v := indexedColumn n l
    let J := positivePositions n l
    ∃! H : Finset ℕ, Pivots v J H ∧ H.card = n.primeFactors.card - 1 ∧
      (supports v J).card = 2^(J.card-H.card) ∧
      ∀ i ∈ J \ H, ∃! T : Finset ℕ, T ⊆ H ∧ Relation v J (insert i T) ∧
        (insert i T) \ H = {i} := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨H,h⟩ := pivots_exist (indexedColumn n l) (positivePositions n l)
  have hh := h.card hp (by rw [indexed_image]; exact hs)
  refine ⟨H,⟨h,hh,h.count,?_⟩,fun _ hw => hw.1.unique h⟩
  intro i hi
  obtain ⟨T,⟨ht,hv⟩,hu⟩ := h.unique_column hi
  refine ⟨T,⟨ht,h.singleton hi ht hv⟩,?_⟩
  rintro S ⟨he,hr,_⟩
  have hzero := hr.2
  rw [sum_insert (fun e => (mem_sdiff.mp hi).2 (he e))] at hzero
  exact hu S ⟨he,add_left_cancel (hzero.trans (double_zero _).symm)⟩

#print axioms ordered_basis
end
end FourSelmer
