import CVThree
import AllTangents

/-! The two axes of the chart are named by the ordinary positive
divisors in (L), using the completed supports, including zero vectors. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}

abbrev WVec (n : ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) := Bits (Fin (nW (n+1) l k p m))
abbrev YVec (n : ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) := Bits (Fin (nY (n+1) l k p m))

def Wlabel (n : ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) (x : WVec n l k p m) :=
  modulus (wSupport (width l k p) (affineValue l k p) m
    (wIndex (n+1) (width l k p) p (affineValue l k p) m) x)

def Ylabel (n : ℕ) (l k : ℤ) (p : ℕ) (m : List ℕ) (y : YVec n l k p m) :=
  modulus (ySupport (width l k p) (affineValue l k p) m
    (yIndex (n+1) (width l k p) (affineValue l k p) m) y)

abbrev MarkQ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (n p : ℕ) (m : List ℕ) :=
  Marked (rational τ σ) ν l k (n+1) p m

namespace Marked
variable (f : MarkQ τ σ ν l k n p m)

abbrev basisClass (x : WVec n l k p m) (y : YVec n l k p m) :
    Two (model ν l k p (twist m)) τ σ :=
  f.mark.rep (0,(x,y))

variable [(model ν l k p (twist m)).IsElliptic]

structure Named : Prop where
  W : ∀ x : WVec n l k p m, let A := Wlabel n l k p m x
    Represents (f.basisClass x 0) (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
      A 1 A
  Y : ∀ y : YVec n l k p m, let A := Ylabel n l k p m y
    Represents (f.basisClass 0 y) (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
      A A 1

def ClassicalFormula : Prop :=
  CasselsOn (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
    (W:=model ν l k p (twist m)) (τ:=τ) (σ:=σ) f.pairing

lemma Named.basis {f : MarkQ τ σ ν l k n p m} (h : Named f) (i : Fin f.frame.a) :
    let q := point (width l k p) (affineValue l k p) m (f.frame.left i)
    Represents (f.basisClass (Pi.basisFun Bit _ i) 0)
      (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p) q 1 q := by
  intro q
  have eq : Wlabel n l k p m (Pi.basisFun Bit _ i) = q := by
    have he := basic_W (width l k p) (affineValue l k p) m f.frame.left i
    exact (congrArg modulus he).trans (prod_singleton _ _)
  rw [←eq]
  exact h.W (Pi.basisFun Bit _ i)

#print axioms Named.basis
end Marked
end FourSelmer.Pick
