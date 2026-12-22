import AllTangents
/-! On each retained input we need only one alternating matrix
in the prescribed basis and three tangent rules. This part works
without a choice of quotient of Sha. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {P Q : Finset ℕ}
  {D : Data (n+1)}

structure Honest (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ)
    (d : Frame (n+1)) : Prop where
  aligned : Aligned (width l k p) p (affineValue l k p) m d
  diagonal : InternalRule ν l k p m d
  mixed : MixedRule ν l k p m d

def HonestRows (P Q : Finset ℕ) (h : ℕ) (ν : Bool) (l k : ℤ)
    (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p → Honest ν l k p m (D m p)

theorem HonestRows.diagram (L : HonestRows P Q h ν l k D)
    (z : Scope P Q l k h) (old : Place.Old Q l k) :
    Diagram P Q l k h D (Place.table z.pool (fixed ν l k)) (mixTable ν l k) := by
  intro m hm p hp hr
  have f := L m p ⟨hm,hp,hr⟩
  have a := f.aligned
  have b := mixed_formula z old hp hm a f.mixed
  have g := internal_formula z old hp hm a f.diagonal b
  have w : ProductsAt (Place.table z.pool (fixed ν l k)) (mixTable ν l k)
      h (width l k p) p (affineValue l k p) m (D m p) := by
    refine ⟨?_,?_,g.WY⟩
    · intro x i hx hi
      exact (g.W x i hx hi).trans (w_read z hp hm a _ x i hx hi).symm
    · intro x j hx hj
      refine (g.Y x j hx hj).trans (prod_congr rfl ?_)
      exact fun q hq => (y_read z hp hm a _ x j hx hq).symm
  exact w.rules a

#print axioms HonestRows.diagram
end FourSelmer.Pick
