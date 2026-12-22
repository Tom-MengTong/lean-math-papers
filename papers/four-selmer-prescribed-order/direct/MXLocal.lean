import MXUnique
import MSAssembly

/-! Uniqueness on each admissible row, even when the scalar extension
maps, Selmer lifts or first pairing witnesses are chosen anew. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {P Q : Finset ℕ}
  {τ τ' : QFinPlaces} {σ σ' : QRealPlace} {D D' : Data (n+1)}

theorem Honest.products {d : Frame (n+1)} (H : Honest ν l k p m d)
    (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q) :
    ProductsAt (Place.table z.pool (fixed ν l k)) (mixTable ν l k)
      h (width l k p) p (affineValue l k p) m d := by
  have a := H.aligned
  have b := mixed_formula z old hp hm a H.mixed
  have g := internal_formula z old hp hm a H.diagonal b
  refine ⟨?_,?_,g.WY⟩
  · intro x i hx hi
    exact (g.W x i hx hi).trans (w_read z hp hm a _ x i hx hi).symm
  · intro x j hx hj
    refine (g.Y x j hx hj).trans (prod_congr rfl ?_)
    exact fun q hq => (y_read z hp hm a _ x j hx hq).symm

/-- The conclusion concerns only retained inputs. No statement about a
matrix inserted to fill the unused entries of a data function is intended. -/
theorem Realized.unique (H : Realized τ σ ν l k P Q h D)
    (K : Realized τ' σ' ν l k P Q h D')
    (z : Scope P Q l k h) (old : Place.Old Q l k)
    (s : RowSize l k p (twist m)) (i : Input P Q (n+1) h l k m p) :
    D m p = D' m p := by
  have := s.nonsingular ν
  obtain ⟨f,N,C,E⟩ := H _ _ i
  obtain ⟨g,N',C',E'⟩ := K _ _ i
  obtain ⟨I,M⟩ := Coordinates.toRules s N C
  obtain ⟨J,R⟩ := Coordinates.toRules s N' C'
  have u := Honest.products ⟨f.aligned,I,M⟩ z old i.2.1 i.1
  have v := Honest.products ⟨g.aligned,J,R⟩ z old i.2.1 i.1
  rw [E,E']
  exact congrArg (lay _ _ _ _ _) (u.unique v)

#print axioms Honest.products
#print axioms Realized.unique
end FourSelmer.Pick
