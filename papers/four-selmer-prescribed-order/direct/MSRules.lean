import MSAxis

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

set_option maxHeartbeats 450000 in
theorem Coordinates.toRules {f : Coordinates τ σ ν l k n p m} (s : RowSize l k p (twist m))
    [(model ν l k p (twist m)).IsElliptic] (N : f.Named) (H : f.Comparison) :
    InternalRule ν l k p m f.frame ∧ MixedRule ν l k p m f.frame := by
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  unfold Coordinates.Comparison at H
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x i _ _
    dsimp only
    rw [mul_add]
    have E := SignedOn.first H hd hp hm (s.sum ν) (N.W x) (N.basis i)
    erw [f.entries]
    exact E
  · intro x j _ _
    dsimp only
    rw [neg_mul,neg_mul,mul_add]
    have E := SignedOn.second H hd hp hm (s.sum ν) (N.Y x) (N.Y (Pi.basisFun Bit _ j))
    erw [f.entries]
    exact E
  · intro i j t u a ha
    rw [mul_add] at ha
    have E := SignedOn.rectangle H hd hp hm (s.sum ν) (N.basis i)
      (N.Y (Pi.basisFun Bit _ j)) a ha
    erw [f.entries]
    exact E

#print axioms Coordinates.toRules
end FourSelmer.Pick
