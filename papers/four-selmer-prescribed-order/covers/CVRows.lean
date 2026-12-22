import CVNames

/-! Read all the relevant terms of a marked pairing matrix from one
Cassels formula. For the mixed entry the second Selmer element is the
entire completed column, never a formal factor of the column. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}
    {P Q : Finset ℕ}

lemma Marked.sign_read (f : MarkQ τ σ ν l k n p m)
    (x x' : WVec n l k p m) (y y' : YVec n l k p m) :
    sgn (f.frame.B.val (x,y) (x',y')) =
      signedPair (W:=model ν l k p (twist m)) (τ:=τ) (σ:=σ)
        f.pairing (f.basisClass x y) (f.basisClass x' y') := rfl

set_option maxHeartbeats 450000 in
theorem Marked.toRules {f : MarkQ τ σ ν l k n p m} (s : RowSize l k p (twist m))
    [(model ν l k p (twist m)).IsElliptic] (N : f.Named) (H : f.ClassicalFormula) :
    InternalRule ν l k p m f.frame ∧ MixedRule ν l k p m f.frame := by
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  unfold Marked.ClassicalFormula at H
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x i _ _
    dsimp only
    rw [mul_add]
    have E := CasselsOn.first H hd hp hm (s.sum ν) (N.W x) (N.basis i)
    erw [←f.sign_read] at E
    exact E
  · intro x j _ _
    dsimp only
    rw [neg_mul,neg_mul,mul_add]
    have E := CasselsOn.second H hd hp hm (s.sum ν) (N.Y x) (N.Y (Pi.basisFun Bit _ j))
    erw [←f.sign_read] at E
    exact E
  · intro i j t u a ha
    rw [mul_add] at ha
    have E := CasselsOn.rectangle H hd hp hm (s.sum ν) (N.basis i)
      (N.Y (Pi.basisFun Bit _ j)) a ha
    erw [←f.sign_read] at E
    exact E

def GeometricRows (f : Marks (rational τ σ) ν l k (n+1) h P Q) : Prop :=
  ∀ m p e, ∀ [_he : (model ν l k p (twist m)).IsElliptic],
    (f m p e).Named ∧ (f m p e).ClassicalFormula

theorem GeometricRows.tangent {f : Marks (rational τ σ) ν l k (n+1) h P Q}
    (H : GeometricRows f)
    (sizes : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m)) :
    TangentRows f := by
  intro m p e
  have s := sizes m e.1 p e.2.1
  have := s.nonsingular ν
  exact Marked.toRules s (H m p e).1 (H m p e).2

#print axioms Marked.toRules
#print axioms GeometricRows.tangent
end FourSelmer.Pick
