import GreedyCut

/-! Work on original integer positions. The conditional row model uses
only the old primes, even for partially filled or unused tags. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n t U p q q' a : ℕ} {m r : List ℕ} {j : Fin (n+1)} {A : Finset ℕ}

def primes (m : List ℕ) (A : Finset ℕ) := A.image (entry m)
def old (r : List ℕ) (j : Fin (n+1)) (A : Finset ℕ) :=
  primes (putAt j (r,0)) A ∩ r.toFinset

lemma entry_current (hr : r.length = n) (j : Fin (n+1)) (q : ℕ) :
    entry (putAt j (r,q)) j.val = q := by
  have hl : j.val < (r.insertIdx j q).length := by
    rw [List.length_insertIdx_of_le_length (by omega : j.val ≤ r.length)]; omega
  rw [putAt,entry,dite_eq_left hl,List.getElem_insertIdx_self]

lemma old_entry (hr : r.length = n) (hi : a < n+1) (hd : a ≠ j.val) (q q' : ℕ) :
    entry (putAt j (r,q)) a = entry (putAt j (r,q')) a ∧ entry (putAt j (r,q)) a ∈ r := by
  have hl (s : ℕ) : a < (r.insertIdx j s).length := by
    rw [List.length_insertIdx_of_le_length (by omega : j.val ≤ r.length)]; omega
  have hh (s : ℕ) : entry (putAt j (r,s)) a = (r.insertIdx j s)[a]'(hl s) := by
    rw [putAt,entry,dite_eq_left (hl s)]
  rw [hh,hh]
  rcases lt_or_gt_of_ne hd with he|he
  · rw [List.getElem_insertIdx_of_lt he,List.getElem_insertIdx_of_lt he]
    exact ⟨rfl,List.getElem_mem _⟩
  · rw [List.getElem_insertIdx_of_gt he,List.getElem_insertIdx_of_gt he]
    exact ⟨rfl,List.getElem_mem _⟩

lemma old_eq (hr : r.length = n) (ha : A ⊆ range (n+1)) (hn : j.val ∉ A) (q : ℕ) :
    old r j A = primes (putAt j (r,q)) A := by
  have h (a : ℕ) (he : a ∈ A) := old_entry (j:=j) hr (mem_range.mp (ha he))
    (fun e => hn (e ▸ he)) 0 q
  have hp : primes (putAt j (r,0)) A ⊆ r.toFinset := by
    intro t ht
    obtain ⟨a,he,rfl⟩ := mem_image.mp ht
    exact List.mem_toFinset.mpr (h _ he).2
  rw [old,inter_eq_left.mpr hp]
  exact image_congr fun a he => (h _ he).1

lemma same_primes (hr : r.length = n) (ha : A ⊆ range (n+1)) (hn : j.val ∉ A) :
    primes (putAt j (r,q)) A = primes (putAt j (r,q')) A :=
  (old_eq hr ha hn q).symm.trans (old_eq hr ha hn q')

lemma inj_entry (nd : m.Nodup) (ha : A ⊆ range m.length) : Set.InjOn (entry m) (A : Set ℕ) := by
  intro i hi j hj he
  have h1 := mem_range.mp (ha hi)
  have h2 := mem_range.mp (ha hj)
  rw [entry,dite_eq_left h1,entry,dite_eq_left h2] at he
  exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp nd
    (a₁:=⟨i,h1⟩) (a₂:=⟨j,h2⟩) he)

lemma supported_on (ha : A ⊆ range m.length) : primes m A ⊆ m.toFinset := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact List.mem_toFinset.mpr (entry_in (mem_range.mp (ha hi)))

lemma positive_on (ha : A ⊆ positivePositions U m) :
    ∀ q ∈ primes m A, jacobiSym (U:ℤ) q = 1 := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp (ha hi)).2

lemma bits_on (nd : m.Nodup) (ha : A ⊆ free t U m) :
    ∑ q ∈ primes m (completed t U m A), bitsAt t U q = 0 := by
  rw [primes,sum_image (inj_entry nd ((completed_ok ha).1.trans (filter_subset _ _)))]
  exact completed_bits ha

#print axioms old_eq
#print axioms bits_on
end
end FourSelmer.Pick
