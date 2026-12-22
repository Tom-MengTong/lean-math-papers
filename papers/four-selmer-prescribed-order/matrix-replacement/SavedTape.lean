import OldLabels

/-! Project the actual support along q and save only later active
entries, with a separate witnessing completion for each bit. -/
open Finset Real FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Chart
noncomputable section
open scoped Classical
variable {h n : ℕ}

def Public.onBit (a : Public n) (i : Fin n) : Side n → Prop :=
  Sum.elim (edge a.i i) (edge a.j i)

lemma active_of_view {a b : Frame n} (e : a.view = b.view) (i : Fin n) (z : Side n) :
    active a i z = active b i z :=
  congrArg (fun x : Public n => x.onBit i z) e

structure Stage (n h : ℕ) where
  P : Finset ℕ
  Q : Finset ℕ
  G : List ℕ → Finset ℕ
  D : Data (n+1)
  t : ℕ → ℕ
  i : Fin (n+1)
  v : Bits (Side (n+1))
  C : Cut (n+1) h
  y : Part (n+1) h
  r : List ℕ

namespace Stage
variable (z : Stage n h) {l k : ℤ} {p p' q : ℕ}
def m (q : ℕ) := ins z.C z.y z.r q
def f (q p : ℕ) := z.D (z.m q) p
def needed (q p : ℕ) := uses z.Q z.G z.D z.i z.v z.C z.y z.r q p
def support := z.P.filter fun p => ∃ q ∈ z.Q, z.needed q p

lemma sub : z.support ⊆ z.P := filter_subset _ _
lemma cover (hq : q ∈ z.Q) (hp : p ∈ z.P) (hu : z.needed q p) : p ∈ z.support :=
  mem_filter.mpr ⟨hp,q,hq,hu⟩

lemma project {R : ℕ → Prop} (H : ∀ q ∈ z.Q, ∀ p ∈ z.P, z.needed q p → R p) :
    ∀ p ∈ z.support, R p := by
  intro p hp
  obtain ⟨hp',q,hq,hu⟩ := mem_filter.mp hp
  exact H q hq p hp' hu

def visible (p : ℕ) (r : Fin (n+1)) (w : Side (n+1)) (q : ℕ) :=
  q ∈ z.Q ∧ z.needed q p ∧ z.i < r ∧ active (z.f q p) r w

def save (p : ℕ) : Tape (n+1) := fun r w =>
  if H : ∃ q, z.visible p r w q then (z.f H.choose p).data r w else 0

def Stable : Prop :=
  ∀ p ∈ z.P, ∀ r w, ∀ q, z.visible p r w q →
    ∀ q', z.visible p r w q' → (z.f q p).data r w = (z.f q' p).data r w

lemma saved (H : z.Stable) (hp : p ∈ z.P) (r : Fin (n+1)) (w : Side (n+1))
    (hu : z.visible p r w q) : z.save p r w = (z.f q p).data r w := by
  have h : ∃ b, z.visible p r w b := ⟨q,hu⟩
  rw [save,dite_eq_left h]
  exact H p hp r w h.choose h.choose_spec q hu

def PublicData (l k : ℤ) : Prop :=
  ∀ q ∈ z.Q, ∀ p ∈ z.P, ∀ p' ∈ z.P,
    z.t p' = z.t p → Same l k (z.y.1.val+1) (z.m q) p p' →
    z.needed q p → z.needed q p' ∧ (z.f q p).view = (z.f q p').view

def label (l k : ℤ) (H : Pool8 h z.Q) (hr : z.r ∈ tuples n z.Q) :=
  makeLabel l k H hr z.y z.save

theorem determine (H : Pool8 h z.Q) (hr : z.r ∈ tuples n z.Q)
    (ht : ∀ p ∈ z.support, z.t p = z.y.1.val+1)
    (pub : z.PublicData l k) (st : z.Stable)
    (hq : q ∈ z.Q) (hp : p ∈ z.support) (hp' : p' ∈ z.support)
    (hl : z.label l k H hr p = z.label l k H hr p')
    (hm : p%q = p'%q) (hc : bitsAt (z.y.1.val+1) (affineValue l k p) q =
      bitsAt (z.y.1.val+1) (affineValue l k p') q) (hu : z.needed q p) :
    z.needed q p' ∧ z.t p = z.t p' ∧ agree z.i (z.f q p) (z.f q p') := by
  obtain ⟨hs,hv⟩ := same_of_label (j:=z.C.pos z.y) hl hm hc
  have he := (ht p hp).trans (ht p' hp').symm
  obtain ⟨hu',hd⟩ := pub q hq p (z.sub hp) p' (z.sub hp') he.symm hs hu
  refine ⟨hu',he,hd,fun r w hlt hb => ?_⟩
  have hb' := (active_of_view hd r w).mp hb
  rw [← z.saved st (z.sub hp) r w (q:=q) ⟨hq,hu,hlt,hb⟩,
    ← z.saved st (z.sub hp') r w (q:=q) ⟨hq,hu',hlt,hb'⟩,hv]

#print axioms determine
end Stage
end
end FourSelmer.Chart
