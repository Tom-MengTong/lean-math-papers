import PXNorm
import ZTGrid
import CasselsArithmetic.ResiduePairBit
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent

/-! Kummer coordinates at rational roots, in the same two axes as
the global cohomological identification. -/
noncomputable section
open TauCeti ContCohomology CasselsRelations.Arith WeierstrassCurve WeierstrassCurve.Affine
namespace FourSelmer.Signed
open Patch
variable {K : Type} [Field K] {X : WeierstrassCurve K}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

/-- The first root is e, the other two e+a and e+b. -/
structure Roots (X : WeierstrassCurve K) (e a b : K) : Prop where
  A1 : X.a₁ = 0
  A2 : X.a₂ = -(3*e+a+b)
  A3 : X.a₃ = 0
  A4 : X.a₄ = 3*e^2 + 2*e*(a+b) + a*b
  A6 : X.a₆ = -e*(e+a)*(e+b)
  left : a ≠ 0
  right : b ≠ 0
  diff : a ≠ b

variable {e a b : K} (r : Roots X e a b)
include r in
theorem Roots.eqn (x y : K) :
    X.toAffine.Equation x y ↔ y^2 = (x-e)*(x-e-a)*(x-e-b) := by
  rw [equation_iff]
  simp only [toAffine,r.A1,r.A2,r.A3,r.A4,r.A6,zero_mul,add_zero]
  ring

include r in
theorem Roots.swap : Roots X (e+a) (-a) (b-a) := by
  refine ⟨r.A1,?_,r.A3,?_,?_,neg_ne_zero.mpr r.left,sub_ne_zero.mpr (Ne.symm r.diff),?_⟩
  · rw [r.A2]; ring
  · rw [r.A4]; ring
  · rw [r.A6]; ring
  intro h
  exact r.right (by linear_combination -h)

include r in
theorem Roots.axis : X.toAffine.polynomialY.evalEval e 0 = 0 := by
  rw [evalEval_polynomialY]
  simp [toAffine,r.A1,r.A3]

variable [X.IsElliptic]
include r in
theorem Roots.point : X.toAffine.Nonsingular e 0 := by
  rw [← equation_iff_nonsingular,r.eqn]
  ring

variable [DecidableEq K]
include r in
def Roots.coord (P : X.toAffine.Point) := X.twoDescentUnit r.point r.axis P

lemma Roots.coord_zero : r.coord 0 = 1 := X.twoDescentUnit_zero _ _

lemma Roots.coord_at {x y : K} (h : X.toAffine.Nonsingular x y) :
    (r.coord (.some x y h):K) = if x = e then a*b else x-e := by
  unfold Roots.coord
  split
  · rename_i hx
    rw [coe_twoDescentUnit_some_of_eq _ _ _ h hx,evalEval_polynomialX]
    simp only [toAffine,r.A1,r.A2,r.A4]
    ring
  · rename_i hx
    exact X.coe_twoDescentUnit_some_of_ne _ _ h hx

include r in
def Roots.line := X.twoTorsionCoeff r.point r.axis

variable [CharZero K]
theorem Roots.project (D : Flat X) :
    D.project r.line = X.twoTorsionCharacter r.point r.axis (two_unit K) := by
  ext w : 1
  rw [twoTorsionCharacter_eq_weilPairing]
  apply ResiduePair.val₂_inj
  exact ResiduePair.symmetric r.line w

theorem Roots.kummer (D : Flat X) (P : X.toAffine.Point) :
    D.extract r.line (X.kummerMap 2 (two_unit K) P) = value (r.coord P) := by
  unfold Flat.extract
  rw [r.project]
  exact explicitCoeff1_twoTorsionCharacter_kummerMap r.point r.axis (two_unit K) P

#print axioms Roots.coord_at
#print axioms Roots.kummer
end FourSelmer.Signed
