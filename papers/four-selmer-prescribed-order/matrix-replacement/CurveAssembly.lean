import GeometricRow

/-! Family assembly. Only retained rows have to be marked. The data on
other rows are never used to compute a term of the pairing estimate. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
open scoped Classical
variable {n h p : ℕ} {l k : ℤ} {ν : Bool} {V : Places}
  {m : List ℕ} {P Q : Finset ℕ} {a : ReadingTable} {c : CrossTable}

def Input (P Q : Finset ℕ) (n h : ℕ) (l k : ℤ) (m : List ℕ) (p : ℕ) :=
  m ∈ tuples n Q ∧ p ∈ P ∧ Retained p (affineValue l k p) h m

abbrev Marks (V : Places) (ν : Bool) (l k : ℤ)
    (n h : ℕ) (P Q : Finset ℕ) :=
  ∀ (m : List ℕ) (p : ℕ), Input P Q n h l k m p → Marked V ν l k n p m

def matrix (f : Marks V ν l k n h P Q) : Data n :=
  fun m p => if e : Input P Q n h l k m p then (f m p e).frame
    else ⟨n,n,(OrderIso.refl _).toOrderEmbedding,(OrderIso.refl _).toOrderEmbedding,0⟩

lemma matrix_eq (f : Marks V ν l k n h P Q) (he : Input P Q n h l k m p) :
    matrix f m p = (f m p he).frame := by rw [matrix,dite_eq_left he]

def LocalProducts (f : Marks V ν l k (n+1) h P Q)
    (a : ReadingTable) (c : CrossTable) : Prop :=
  ∀ m p e, ProductsAt a c h (width l k p) p (affineValue l k p) m (f m p e).frame

lemma LocalProducts.diagram {f : Marks V ν l k (n+1) h P Q} (L : LocalProducts f a c) :
    Diagram P Q l k h (matrix f) a c := by
  intro m hm p hp hr
  have e : Input P Q (n+1) h l k m p := ⟨hm,hp,hr⟩
  rw [matrix_eq f e]
  exact (L m p e).rules (f m p e).aligned

lemma record_all (f : Marks V ν l k n h P Q)
    (hs : ∀ m ∈ tuples n Q, ∀ p ∈ P, RowSize l k p (twist m)) :
    ∀ m ∈ tuples n Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
    (matrix f m p).records (realRow V ν l k p (twist m)) := by
  intro m hm p hp hr
  have e : Input P Q n h l k m p := ⟨hm,hp,hr⟩
  rw [matrix_eq f e]
  exact (f m p e).record (hs _ hm _ hp)

#print axioms LocalProducts.diagram
#print axioms record_all
end FourSelmer.Pick
