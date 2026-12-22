import VisibleMixed

/-! All hypotheses on a retained matrix are now pointwise. This file
checks the active mask and the public part required by the replacement
argument at the auxiliary affine row. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {n p p' q h : ℕ} {m r : List ℕ} {l k : ℤ} {P Q : Finset ℕ}
  {D : Data (n+1)} {a : ReadingTable} {c : CrossTable}
  {i : Fin (n+1)} {v : Bits (Side (n+1))} {hh : 1 ≤ h} {y : Part (n+1) h}

structure Rules (a : ReadingTable) (c : CrossTable) (h t p U : ℕ)
    (m : List ℕ) (d : Frame (n+1)) : Prop where
  align : Aligned t p U m d
  inside : Internal a h t p U m d
  cross : MixedAt c t p U m d

def Diagram (P Q : Finset ℕ) (l k : ℤ) (h : ℕ) (D : Data (n+1))
    (a : ReadingTable) (c : CrossTable) : Prop :=
  ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
    Rules a c h (width l k p) p (affineValue l k p) m (D m p)

def stepAt (P Q : Finset ℕ) (l k : ℤ) (hh : 1 ≤ h) (D : Data (n+1))
    (i : Fin (n+1)) (v : Bits (Side (n+1))) (y : Part (n+1) h) (r : List ℕ) :=
  Stage.mk P Q (good P l k h) D (width l k) i v (cut l k hh i v) y r

structure InUse (P Q : Finset ℕ) (l k : ℤ) (h : ℕ) (D : Data (n+1))
    (a : ReadingTable) (c : CrossTable) (i : Fin (n+1)) (v : Bits (Side (n+1)))
    (y : Part (n+1) h) (m : List ℕ) (p : ℕ) : Prop where
  tuple : m ∈ tuples (n+1) Q
  base : p ∈ P
  ret : Retained p (affineValue l k p) h m
  law : Rules a c h (width l k p) p (affineValue l k p) m (D m p)
  label : Decoded (width l k p) (affineValue l k p) m i v y
  dir : live (D m p) i v

variable (d : Scope P Q l k h) (pos : ∀ p ∈ P, 0 < width l k p) (A : Diagram P Q l k h D a c)
include d pos A

theorem in_use (hu : (stepAt P Q l k hh D i v y r).needed q p) :
    InUse P Q l k h D a c i v y (putAt (moving i y) (r,q)) p := by
  obtain ⟨hm,hg,he,hv⟩ := hu
  obtain ⟨hp,hr⟩ := mem_filter.mp hg
  exact ⟨hm,hp,hr,A _ hm _ hp hr,
    decode (hh:=hh) (d.free _ hp) rfl (pos _ hp) hr ((mem_tuples _ _ _).mp hm).1 he,hv⟩

theorem public_part :
    (stepAt P Q l k hh D i v y r).PublicData l k := by
  intro q _ p hp p' hp' he hs hu
  change width l k p' = width l k p at he
  have z := in_use d pos A hu
  let m := putAt (moving i y) (r,q)
  change Same l k (y.1.val+1) m p p' at hs
  rw [←z.label.size] at hs
  have e := public_data (d.positive _ hp) (d.positive _ hp') hs
  have ht := e.retained (d.free _ hp) (d.free _ hp') rfl he (pos _ hp) z.ret
  have h' := A m z.tuple p' hp' ht
  rw [he] at h'
  have hv := e.view z.law.align h'.align z.law.cross h'.cross
  refine ⟨⟨z.tuple,mem_filter.mpr ⟨hp',ht⟩,?_,?_⟩,hv⟩
  · change part hh (width l k p') (affineValue l k p') m i v = y
    rw [he,←e.mask z.law.align z.dir]
    exact hu.2.2.1
  · exact fun w hw => (active_of_view hv i w).mp (z.dir w hw)

#print axioms public_part
end
end FourSelmer.Pick
