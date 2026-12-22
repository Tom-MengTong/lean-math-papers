import DiagramReplace

/-! Canonical ordered bases on actual integer tuples. Use the order
of replacement for vectors of coordinates, without sorting the primes
by numerical value. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
noncomputable section
variable {n t p U : ℕ} {m : List ℕ}

def leftSlots (n t p U : ℕ) (m : List ℕ) := slots n (piv t U m) (positivePositions p m)
def rightSlots (n t U : ℕ) (m : List ℕ) := slots n (piv t U m) (free t U m)
abbrev wDim (n t p U : ℕ) (m : List ℕ) := (leftSlots n t p U m).card
abbrev yDim (n t U : ℕ) (m : List ℕ) := (rightSlots n t U m).card

def wIndex (n t p U : ℕ) (m : List ℕ) : Fin (wDim n t p U m) ↪o Fin n :=
  (leftSlots n t p U m).orderEmbOfFin rfl
def yIndex (n t U : ℕ) (m : List ℕ) : Fin (yDim n t U m) ↪o Fin n :=
  (rightSlots n t U m).orderEmbOfFin rfl

def lay (n t p U : ℕ) (m : List ℕ) (B : Form (wDim n t p U m) (yDim n t U m)) :
    Frame n := ⟨_,_,wIndex n t p U m,yIndex n t U m,B⟩

lemma laid_out (B : Form (wDim n t p U m) (yDim n t U m)) :
    Aligned t p U m (lay n t p U m B) := by
  constructor
  · intro i
    have he : Set.range (lay n t p U m B).left = (leftSlots n t p U m : Set (Fin n)) :=
      range_orderEmbOfFin _ rfl
    rw [he]; exact slots_mem i
  · intro i
    have he : Set.range (lay n t p U m B).right = (rightSlots n t U m : Set (Fin n)) :=
      range_orderEmbOfFin _ rfl
    rw [he]; exact slots_mem i

lemma left_points {N : ℕ} {d : Frame N} (a : Aligned t p U m d) (hl : m.length = N) :
    univ.image (atIndex N (piv t U m) ∘ d.left) = positivePositions p m := by
  have hr : univ.image d.left = slots N (piv t U m) (positivePositions p m) := by
    ext i
    simpa [Set.mem_range] using a.left i
  rw [← image_image,hr]
  exact slots_image (hl ▸ filter_subset _ _)

lemma right_points {N : ℕ} {d : Frame N} (a : Aligned t p U m d) (hl : m.length = N) :
    univ.image (atIndex N (piv t U m) ∘ d.right) = free t U m := by
  have hr : univ.image d.right = slots N (piv t U m) (free t U m) := by
    ext i
    simpa [Set.mem_range] using a.right i
  rw [← image_image,hr]
  exact slots_image (hl ▸ sdiff_subset.trans (filter_subset _ _))

#print axioms laid_out
#print axioms right_points
end
end FourSelmer.Pick
