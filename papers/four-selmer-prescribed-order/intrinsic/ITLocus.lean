import ULMatch
import EVGeometry

/-! One evaluation on a genuine cover, with no universal quantifier
over the rational tangent points. -/
open Finset FourSelmer.Replace FourSelmer.Place FourSelmer.Place.Cover FourSelmer.NormGrid
noncomputable section
open scoped Classical
namespace FourSelmer.Pick

def oneW (A q : ℕ) (U V : ℚ) (v : Bit) : Prop :=
  ∃ a c : Point A, ∃ ha : a.N = U+V, ∃ hc : c.N = U,
    Other.z.Observed (U:=U) (V:=V) (a:=A) (b:=1) (c:=A)
      (Line.forward a ha) (Line.forward c hc) q (sgn v)

def oneY (A q : ℕ) (U V : ℚ) (v : Bit) : Prop :=
  ∃ a c : Point A, ∃ ha : a.N = -(U+V), ∃ hc : c.N = -V,
    Other.y.Observed (U:=U) (V:=V) (a:=A) (b:=A) (c:=1)
      (Line.reverse a ha) (Line.reverse c hc) q (sgn v)

variable {A q : ℕ} {U V : ℚ} {x y : Bit}

lemma TestedW.once (e : TestedW A q U V x) : oneW A q U V x := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩,o⟩ := e
  exact ⟨a,c,ha,hc,o a c ha hc⟩

lemma TestedY.once (e : TestedY A q U V x) : oneY A q U V x := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩,o⟩ := e
  exact ⟨a,c,ha,hc,o a c ha hc⟩

lemma oneW.eq (r : PairRule A q (U+V) U (sgn y)) (e : oneW A q U V x) : x = y := by
  obtain ⟨a,c,ha,hc,f,h,hn,loc,eq⟩ := e
  exact sgn_inj (eq.trans ((r a c ha hc).rule f h hn (fun p _ => back_W ha hc (loc p))).symm)

lemma oneY.eq (r : PairRule A q (-(U+V)) (-V) (sgn y)) (e : oneY A q U V x) :
    x = y := by
  obtain ⟨a,c,ha,hc,f,h,hn,loc,eq⟩ := e
  exact sgn_inj (eq.trans ((r a c ha hc).rule f h hn (fun p _ => back_Y ha hc (loc p))).symm)

/-- A convention outside the domain of actual readings. -/
def observeBit (R : Bit → Prop) : Bit := if R 1 then 1 else 0

lemma observeBit.eq {R : Bit → Prop} (e : R x) (u : ∀ v, R v → v = x) :
    observeBit R = x := by
  unfold observeBit
  split
  · next h => exact u 1 h
  · next h =>
    have a : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    exact ((a x).resolve_right (fun hx => h (hx ▸ e))).symm

#print axioms oneW.eq
#print axioms oneY.eq
#print axioms observeBit.eq
end FourSelmer.Pick
