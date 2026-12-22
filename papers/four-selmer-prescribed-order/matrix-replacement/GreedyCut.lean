import ActiveSlots

/-! The actual direction-dependent cut. It stores the pivot set,
the total borrowed set of the later Y source, and the borrowed set
of the target. The latter is kept inside the moving test. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {n t h p p' U V : ℕ} {m : List ℕ} {d : Frame n} {l k : ℤ}
  {i : Fin n} {v : Bits (Side n)} {hh : 1 ≤ h} {y : Part n h}

def code (n : ℕ) (hh : 1 ≤ h) (H K T : Finset ℕ) : Part n h :=
  if x : H ⊆ range n ∧ H.card < h.sqrt then tag n h H.card H K T x.2 x.1 rfl
  else tag n h 0 ∅ ∅ ∅ (Nat.le_sqrt'.mpr (by simpa using hh)) (empty_subset _) rfl

def part (hh : 1 ≤ h) (t U : ℕ) (m : List ℕ) (i : Fin n) (v : Bits (Side n)) : Part n h :=
  code n hh (piv t U m)
    (borrow t U m (chosenSet (piv t U m) (R v)))
    (borrow t U m (target t U m i (R v)))

def width (l k : ℤ) (p : ℕ) := (affineValue l k p).primeFactors.card

def good (P : Finset ℕ) (l k : ℤ) (h : ℕ) (m : List ℕ) : Finset ℕ :=
  P.filter fun p => Retained p (affineValue l k p) h m

def cut (l k : ℤ) (hh : 1 ≤ h) (i : Fin n) (v : Bits (Side n)) : Cut n h where
  pos := moving i
  key m p := part hh (width l k p) (affineValue l k p) m i v

structure Decoded (t U : ℕ) (m : List ℕ) (i : Fin n) (v : Bits (Side n)) (y : Part n h) :
    Prop where
  size : t = y.1.val+1
  kept : Piv y = piv t U m
  source : sourceMask y = borrow t U m (chosenSet (piv t U m) (R v))
  dest : targetMask y = borrow t U m (target t U m i (R v))

lemma decode (hf : Squarefree U) (ht : U.primeFactors.card = t) (ht0 : 0 < t)
    (hg : Retained p U h m) (hl : m.length = n) (he : part hh t U m i v = y) :
    Decoded t U m i v y := by
  have hc := piv_size hf ht (card_pos.mp (by omega)) hg.2.1
  have hs : t ≤ h.sqrt := Nat.le_sqrt'.mpr (ht ▸ hg.2.2)
  have hr : piv t U m ⊆ range n := by
    rw [←hl]
    exact (piv_ok _ _ _).sub.trans (filter_subset _ _)
  have h1 : piv t U m ⊆ range n ∧ (piv t U m).card < h.sqrt := ⟨hr,by omega⟩
  subst y
  rw [part,code,dite_eq_left h1]
  refine ⟨?_,tagPiv,tagSource (borrow_sub _ _ _ _),tagTarget (borrow_sub _ _ _ _)⟩
  dsimp [tag]
  omega

lemma Decoded.pos (e : Decoded t U m i v y) :
    (moving i y).val = atIndex n (piv t U m) i := by rw [moving_val,e.kept]

lemma EqualData.mask (e : EqualData t p p' U V m) (a : Aligned t p U m d)
    (hv : live d i v) : part hh t U m i v = part hh t V m i v := by
  have hx := (split_live hv).2
  have hs := e.borrowed _ (a.Yset hx)
  have ht := e.borrowed _ (target_free a hx)
  rw [part,part,hs,ht,target,target,e.pivots]

#print axioms decode
#print axioms EqualData.mask
end
end FourSelmer.Pick
