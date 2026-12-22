import RCProducts
import MXSamples

/-! The independently constructed matrices agree on each observed row
with every restriction satisfying the tangent comparison. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {P Q : Finset ℕ} {m : List ℕ}
    {ν : Bool} {D D' : Data (n+1)} {τ : QFinPlaces} {σ : QRealPlace}

def Computation (ν : Bool) (l k : ℤ) (P Q : Finset ℕ) (h : ℕ)
    (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p → ∃ B,
    Computed ν l k p m (lay (n+1) (width l k p) p (affineValue l k p) m B) ∧
      D m p = lay (n+1) (width l k p) p (affineValue l k p) m B

variable (z : Scope P Q l k h) (old : Place.Old Q l k)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
include z old s

theorem compute_rows (ν : Bool) : ∃ D : Data (n+1), Computation ν l k P Q h D := by
  choose B hb using fun m p (i : Input P Q (n+1) h l k m p) =>
    compute_at n z old i.2.1 i.1 (s _ i.1 _ i.2.1) ν
  refine ⟨fun m p => if e : Input P Q (n+1) h l k m p then
    lay (n+1) (width l k p) p (affineValue l k p) m (B m p e)
    else ⟨n+1,n+1,(OrderIso.refl _).toOrderEmbedding,(OrderIso.refl _).toOrderEmbedding,0⟩,?_⟩
  exact fun m p e => ⟨B m p e,hb m p e,dite_eq_left e⟩

theorem Computation.diagram (f : Computation ν l k P Q h D) :
    Diagram P Q l k h D (Place.table z.pool (fixed ν l k)) (mixTable ν l k) := by
  intro m hm p hp rest
  obtain ⟨B,E,e⟩ := f _ _ ⟨hm,hp,rest⟩
  rw [e]
  exact (Computed.products z old hp hm (s _ hm _ hp) E).rules E.aligned

theorem Computation.unique (f : Computation ν l k P Q h D)
    (g : Computation ν l k P Q h D') (i : Input P Q (n+1) h l k m p) : D m p = D' m p := by
  obtain ⟨B,E,e⟩ := f _ _ i
  obtain ⟨C,F,a⟩ := g _ _ i
  have u := Computed.products z old i.2.1 i.1 (s _ i.1 _ i.2.1) E
  have v := Computed.products z old i.2.1 i.1 (s _ i.1 _ i.2.1) F
  rw [e,a]
  exact congrArg (lay _ _ _ _ _) (u.unique v)

theorem Computation.agrees (f : Computation ν l k P Q h D)
    (g : Restricted τ σ ν l k P Q h D') (i : Input P Q (n+1) h l k m p) : D m p = D' m p := by
  have size := s _ i.1 _ i.2.1
  have := size.nonsingular ν
  obtain ⟨B,E,e⟩ := f _ _ i
  obtain ⟨a,_,_,eq⟩ := g _ _ i
  have u := Computed.products z old i.2.1 i.1 size E
  have v := (g.rules i size).products z old i.2.1 i.1
  rw [eq] at v
  rw [e,eq]
  exact congrArg (lay _ _ _ _ _) (u.unique v)

#print axioms compute_rows
#print axioms Computation.unique
#print axioms Computation.agrees
end FourSelmer.Pick
