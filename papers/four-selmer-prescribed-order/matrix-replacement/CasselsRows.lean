import TangentRead
import PublicReplace

/-! The W and Y hypotheses use projective points on two quadrics,
ordinary rational tangents and local Hilbert symbols. They mention
neither branch readings nor the arithmetic replacement. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p : ℕ} {l k : ℤ} {ν : Bool} {P Q : Finset ℕ} {I : Finset ℕ}

def unitSign (ν : Bool) : ℚ := if ν then 1 else -1
def baseS (ν : Bool) (k : ℤ) : ℚ := unitSign ν * k
def baseP (ν : Bool) (l : ℤ) : ℚ := -unitSign ν * l

lemma L_shift (ν : Bool) (l : ℤ) (p : ℕ) :
    leftShift ν l p = baseP ν l * p := by
  cases ν <;> simp [leftShift,baseP,unitSign]
lemma R_shift (ν : Bool) (l k : ℤ) (p : ℕ) :
    rightShift ν l k p = unitSign ν * affineValue l k p := by
  cases ν <;> simp [rightShift,unitSign]

lemma S_shift (ν : Bool) (pos : 0 < l*(p:ℤ)+k) :
    leftShift ν l p + rightShift ν l k p = baseS ν k := by
  have he : (affineValue l k p:ℚ) = l*(p:ℚ)+k := by
    exact_mod_cast (show (affineValue l k p:ℤ) = l*(p:ℤ)+k from Int.toNat_of_nonneg pos.le)
  rw [L_shift,R_shift,he,baseP,baseS]; ring

lemma sign_safe (H : Pool8 h Q) (hi : I ⊆ Q) (hn : I.Nonempty) (ν : Bool) :
    Place.Safe I (unitSign ν) := by
  cases ν
  · exact Place.Safe.pos.minus H hi hn
  · exact Place.Safe.pos

def fixed (ν : Bool) (l k : ℤ) : Place.Fixed where
  branch := choices
  w := Place.fixedMark choices (baseS ν k) (baseP ν l)
  y := Place.fixedMark choices (baseS ν k) (unitSign ν)

structure InternalRule (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ) (d : Frame (n+1)) : Prop where
  W : ∀ (x : Bits (Fin d.a)) (i : Fin d.a), x ≠ 0 → x i = 0 →
    let I := wSupport (width l k p) (affineValue l k p) m d.left x
    let q := point (width l k p) (affineValue l k p) m (d.left i)
    Place.PairRule (modulus I) q
      (2*twist m*(leftShift ν l p + rightShift ν l k p))
      (2*twist m*leftShift ν l p)
      (sgn (d.B.val (x,0) (Pi.basisFun Bit _ i,0)))
  Y : ∀ (x : Bits (Fin d.b)) (j : Fin d.b), x ≠ 0 → x j = 0 →
    let I := ySupport (width l k p) (affineValue l k p) m d.right x
    let J := ySupport (width l k p) (affineValue l k p) m d.right (Pi.basisFun Bit _ j)
    Place.PairRule (modulus I) (modulus J)
      (-(2*twist m)*(leftShift ν l p + rightShift ν l k p))
      (-(2*twist m)*rightShift ν l k p)
      (sgn (d.B.val (0,x) (0,Pi.basisFun Bit _ j)))

def CrossRule (c : CrossTable) (l k : ℤ) (p : ℕ) (m : List ℕ) (d : Frame (n+1)) : Prop :=
  ∀ (i : Fin d.a) (j : Fin d.b),
    let t := width l k p
    let U := affineValue l k p
    d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j) =
      c m (point t U m (d.left i)) (ySupport t U m d.right (Pi.basisFun Bit _ j))
        (p % point t U m (d.left i))

#print axioms S_shift
end FourSelmer.Pick
