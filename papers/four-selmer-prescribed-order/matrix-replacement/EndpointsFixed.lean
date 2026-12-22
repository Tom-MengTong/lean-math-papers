import OldPrimes

/-! Decode a single direction into the exact two prime sources and
the auxiliary factors of the target. All three finite sets used by
the averaging argument are chosen before the moving prime and row. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n t U p q h : ℕ} {m r : List ℕ} {i : Fin (n+1)}
  {v : Bits (Side (n+1))} {y : Part (n+1) h} {d : Frame (n+1)}
  {e : Ends r} {l k : ℤ}

def ends (r : List ℕ) (y : Part (n+1) h) (i : Fin (n+1)) (v : Bits (Side (n+1))) :
    Ends r where
  I := old r (moving i y) (chosenSet (Piv y) (L v))
  J := old r (moving i y) (chosenSet (Piv y) (R v) ∪ sourceMask y)
  T := old r (moving i y) (targetMask y)
  subI := inter_subset_right
  subJ := inter_subset_right
  subT := inter_subset_right

structure Identifies (e : Ends r) (t U : ℕ) (m : List ℕ) (i : Fin (n+1))
    (v : Bits (Side (n+1))) (q : ℕ) : Prop where
  W : e.I = primes m (chosenSet (piv t U m) (L v))
  Y : e.J = primes m (completed t U m (chosenSet (piv t U m) (R v)))
  extra : e.T = primes m (borrow t U m (target t U m i (R v)))
  current : entry m (atIndex (n+1) (piv t U m) i) = q

theorem identify (hr : r.length = n) (hl : m.length = n+1) (hm : m = putAt (moving i y) (r,q))
    (a : Aligned t p U m d) (hv : live d i v) (hd : Decoded t U m i v y) :
    Identifies (ends r y i v) t U m i v q := by
  have h (A : Finset ℕ) (ha : A ⊆ range m.length)
      (hn : atIndex (n+1) (piv t U m) i ∉ A) :
      old r (moving i y) A = primes m A := by
    rw [hl] at ha
    rw [←hd.pos] at hn
    rw [old_eq hr ha hn q,←hm]
  obtain ⟨hw,hy⟩ := split_live hv
  constructor
  · simp only [ends,hd.kept]
    exact h _ ((a.Wset hw).trans (filter_subset _ _)) (avoid_current _ hw)
  · simp only [ends,hd.kept,hd.source]
    exact h _ ((completed_ok (a.Yset hy)).1.trans (filter_subset _ _)) (a.no_current_in_Y hy)
  · simp only [ends,hd.dest]
    exact h _ ((borrow_sub _ _ _ _).trans ((piv_ok _ _ _).sub.trans (filter_subset _ _)))
      (target_avoid a hy)
  · rw [←hd.pos,hm,entry_current hr]

lemma Identifies.nz (eq : Identifies e t U m i v q) (hv : v ≠ 0) :
    e.I.Nonempty ∨ e.J.Nonempty := by
  rw [eq.W,eq.Y]
  rcases one_present hv with hw|hy
  · exact Or.inl ((chosen_ne _ hw).image (entry m))
  · exact Or.inr (((chosen_ne _ hy).mono subset_union_left).image (entry m))

lemma Identifies.qualified (eq : Identifies e t (affineValue l k p) m i v q)
    (a : Aligned t p (affineValue l k p) m d) (hv : live d i v) (nd : m.Nodup)
    (ht : (affineValue l k p).primeFactors.card = t)
    (hg : Retained p (affineValue l k p) h m) : e.Qualified t l k p := by
  obtain ⟨hw,hy⟩ := split_live hv
  have hs := a.Wset hw
  have hs' := a.Yset hy
  constructor
  · exact ht
  · rw [eq.W]
    exact Nat.Coprime.of_dvd_left
      (prod_dvd_prod_of_subset _ _ id (supported_on (hs.trans (filter_subset _ _))))
      (Nat.coprime_mul_iff_right.mp hg.1).2
  · rw [eq.W]; exact positive_on hs
  · rw [eq.Y]; exact positive_on (completed_ok hs').1
  · rw [eq.Y]; exact bits_on nd hs'

#print axioms identify
#print axioms Identifies.nz
#print axioms Identifies.qualified
end
end FourSelmer.Pick
