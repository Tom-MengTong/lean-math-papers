import ULComplete
import ULMatch

/-! Invert the geometric observation. Even the existential condition
on the actual tangent values forces all entries of the computed form. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Place FourSelmer.Place.Recip FourSelmer.Place.Constancy
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} [(model ν l k p (twist m)).IsElliptic]

structure UniformReadings (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ)
    (d : Frame (n+1)) : Prop where
  first : ∀ x y, PairRule (wAddress l k p m d x) (wAddress l k p m d y)
    (Urow ν l p m + Vrow ν l k p m) (Urow ν l p m) (sgn (d.B.val (x,0) (y,0)))
  second : ∀ x y, PairRule (yAddress l k p m d x) (yAddress l k p m d y)
    (-(Urow ν l p m + Vrow ν l k p m)) (-(Vrow ν l k p m)) (sgn (d.B.val (0,x) (0,y)))
  rect : MixedRule ν l k p m d

variable (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
  (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (D : LinkedRow l k p m)
  (g : TangentRow τ σ ν l k p m d)
include z old hp hm s D g

theorem TangentRow.compute : Computed ν l k p m d := by
  obtain ⟨f⟩ := g.atlas
  refine ⟨g.layout,?_,?_,?_⟩
  · intro x y
    exact TestedW.eq (Atlas.first_rule z old hp hm s D g.layout f x y) (g.first x y)
  · intro x y
    exact TestedY.eq (Atlas.second_rule z old hp hm s D g.layout f x y) (g.second x y)
  intro i j
  have h := g.rect i j
  rw [wAddress_basis] at h
  apply TestedWY.eq _ h
  intro a e
  apply Atlas.cross_rule z old hp hm s D g.layout f i j a
  rw [mul_add]
  exact e

theorem TangentRow.every : UniformReadings ν l k p m d := by
  obtain ⟨f⟩ := g.atlas
  have c := TangentRow.compute z old hp hm s D g
  constructor
  · intro x y
    rw [c.first]
    exact Atlas.first_rule z old hp hm s D g.layout f x y
  · intro x y
    rw [c.second]
    exact Atlas.second_rule z old hp hm s D g.layout f x y
  intro i j
  rw [c.cross i j]
  exact Atlas.cross_rule z old hp hm s D g.layout f i j

omit z old hp hm s D g [(model ν l k p (twist m)).IsElliptic] in
theorem UniformReadings.honest (a : Aligned (width l k p) p (affineValue l k p) m d)
    (h : UniformReadings ν l k p m d) : Honest ν l k p m d := by
  refine ⟨a,⟨?_,?_⟩,h.rect⟩
  · intro x i _ _
    have e := h.first x (Pi.basisFun Bit _ i)
    rw [wAddress_basis] at e
    dsimp only
    rw [mul_add]
    exact e
  intro x j _ _
  dsimp only
  rw [neg_mul,neg_mul,mul_add]
  exact h.second x _

#print axioms TangentRow.compute
#print axioms TangentRow.every
#print axioms UniformReadings.honest
end FourSelmer.Pick
