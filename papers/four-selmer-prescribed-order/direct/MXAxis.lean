import MXSlice

/-! The two axes of the chart are named by the ordinary positive
divisors in (L), using the completed supports, including zero vectors. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}


namespace PartialDescent.Named
variable {f : PartialDescent τ σ ν l k n p m} [(model ν l k p (twist m)).IsElliptic]
lemma W (h : f.Named) (x : WVec n l k p m) :
    let A := Wlabel n l k p m x
    Represents (f.basisClass x 0) (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
      A 1 A := by
  have hx := h (x,0)
  dsimp only [ProductClass] at hx
  erw [supportsOf_left,label_empty,Nat.cast_one,mul_one] at hx
  exact hx

lemma Y (h : f.Named) (x : YVec n l k p m) :
    let A := Ylabel n l k p m x
    Represents (f.basisClass 0 x) (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
      A A 1 := by
  have hx := h (0,x)
  dsimp only [ProductClass] at hx
  erw [supportsOf_right,label_empty,Nat.cast_one,one_mul] at hx
  exact hx

lemma basis (h : Named f) (i : Fin f.frame.a) :
    let q := point (width l k p) (affineValue l k p) m (f.frame.left i)
    Represents (f.basisClass (Pi.basisFun Bit _ i) 0)
      (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p) q 1 q := by
  intro q
  have eq : Wlabel n l k p m (Pi.basisFun Bit _ i) = q := by
    have he := basic_W (width l k p) (affineValue l k p) m f.frame.left i
    exact (congrArg modulus he).trans (prod_singleton _ _)
  rw [←eq]
  exact h.W (Pi.basisFun Bit _ i)

#print axioms W
#print axioms Y
#print axioms basis
end PartialDescent.Named
end FourSelmer.Pick
