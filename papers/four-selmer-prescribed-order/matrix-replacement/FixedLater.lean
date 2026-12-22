import InternalReads

/-! If two completions have the same pivot set, all later indices refer
to the same primes. A later live right direction also keeps its unique
borrowed sets, since only a nonpivot can move in that case. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {N t U p q q' h : ℕ} {m m' r : List ℕ} {i j : Fin N} {d d' : Frame N}
  {H A : Finset ℕ} {u : Bits (Fin N)}

def after (j : Fin N) (u : Bits (Fin N)) := ∀ k, u k ≠ 0 → j < k

lemma later_known {b : ℕ} {e : Fin b ↪o Fin N} (hv : OnSide e j u) :
    after j u := fun k hk => (hv k hk).2.2

lemma later_avoid (H : Finset ℕ) (hi : i < j) (hv : after j u) :
    atIndex N H i ∉ chosenSet H u := by
  intro hu
  obtain ⟨k,hk,he⟩ := mem_image.mp hu
  exact (hi.trans (hv k (mem_filter.mp hk).2)).ne ((atIndex_inj N H he).symm)

structure Shift (t U : ℕ) (m m' : List ℕ) (i : Fin N) : Prop where
  len : m.length = N
  pivots : piv t U m = piv t U m'
  other : ∀ x < N, x ≠ atIndex N (piv t U m) i → entry m x = entry m' x

theorem shift {n : ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))} {y : Part (n+1) h}
    (hr : r.length = n) (hl : m.length = n+1) (hm : m = putAt (moving i y) (r,q))
    (hm' : m' = putAt (moving i y) (r,q'))
    (he : Decoded t U m i v y) (he' : Decoded t U m' i v y) :
    Shift t U m m' i := by
  refine ⟨hl,he.kept.symm.trans he'.kept,fun x hx hn => ?_⟩
  rw [←he.pos] at hn
  rw [hm,hm']
  exact (old_entry hr hx hn q q').1

namespace Shift
variable (c : Shift t U m m' i)
include c

lemma same (hs : A ⊆ range N) (hn : atIndex N (piv t U m) i ∉ A) :
    primes m A = primes m' A :=
  image_congr fun x hx => c.other x (mem_range.mp (hs hx)) (fun e => hn (e ▸ hx))

omit c in
lemma point_eq {n : ℕ} {i j : Fin (n+1)} (c : Shift t U m m' i) (hi : i < j) :
    point t U m j = point t U m' j := by
  unfold point
  rw [←c.pivots]
  exact c.other _ (atIndex_lt j) fun he => hi.ne (atIndex_inj _ _ he).symm

lemma borrowed (hn : atIndex N (piv t U m) i ∉ piv t U m)
    (ha : A ⊆ free t U m) (hb : A ⊆ free t U m')
    (hz : atIndex N (piv t U m) i ∉ A) :
    borrow t U m A = borrow t U m' A ∧
    primes m (borrow t U m A) = primes m' (borrow t U m' A) := by
  have hh : piv t U m ⊆ range N := by
    rw [←c.len]
    exact (piv_ok _ _ _).sub.trans (filter_subset _ _)
  have hc {B : Finset ℕ} (hB : B ⊆ range N) (he : atIndex N (piv t U m) i ∉ B) :
      ∀ j ∈ B, cols t U m j = cols t U m' j := by
    intro j hj
    rw [cols,cols,c.other j (mem_range.mp (hB hj)) (fun e => he (e ▸ hj))]
  have hs : A ⊆ range N := by
    rw [←c.len]; exact (ha.trans sdiff_subset).trans (filter_subset _ _)
  have he := borrow_transfer ha hb c.pivots (hc hh hn) (hc hs hz)
  refine ⟨he,?_⟩
  rw [←he]
  exact c.same ((borrow_sub _ _ _ _).trans hh) (fun e => hn (borrow_sub _ _ _ _ e))

end Shift

#print axioms shift
#print axioms Shift.borrowed
end
end FourSelmer.Pick
