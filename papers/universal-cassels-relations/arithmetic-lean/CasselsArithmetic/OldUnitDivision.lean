module

public import CasselsArithmetic.OldUnitInertia
public import CasselsArithmetic.LocalEightInert

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]
variable {X : WeierstrassCurve ℚ_[p]}
open Mixed Delta

def division (e : C) (P : (X⁄C).toAffine.Point) : C :=
  ((P.xCoord-e)^2 + (X⁄C).toAffine.polynomialX.evalEval e 0) / (X⁄C).toAffine.polynomialY.evalEval P.xCoord P.yCoord

theorem equivariance {e : C} (s : G) (v : s e = e) (P : (X⁄C).toAffine.Point) :
    s (division e P) = division e (Point.map s.toAlgHom P) := by
  simp [division,evalEval_polynomialY,evalEval_polynomialX,map_ofNat,v]

theorem radical_eq {e : C} (H : (X⁄C).toAffine.Nonsingular e 0) (a : (X⁄C).toAffine.polynomialY.evalEval e 0 = 0)
    {P : (X⁄C).toAffine.Point} (n : P+P ≠ 0) :
    (division e P)^2 = (P+P).xCoord-e := by
  cases P with
  | zero => exact (n (zero_add _)).elim
  | some x y h =>
    have j := mt (Point.some_add_self_eq_zero_iff h).mpr n
    simp only [division,Point.xCoord_some,Point.yCoord_some,div_pow]
    exact (div_eq_iff (pow_ne_zero 2 j)).mpr
      (Point.xCoord_add_self_sub_mul_sq H.1 a h j).symm

theorem radical_move {e : C} (H : (X⁄C).toAffine.Nonsingular e 0) (a : (X⁄C).toAffine.polynomialY.evalEval e 0 = 0)
    {P R : (X⁄C).toAffine.Point} (n : P+P ≠ 0) (r : R+R = 0) (s : G) (v : s e = e)
    (t : Point.map s.toAlgHom P = P + R) :
    s (division e P) = (if R = 0 ∨ R = Point.some e 0 H then 1 else -1) * division e P := by
  rw [equivariance s v,t]
  cases P with
  | zero => exact (n (zero_add _)).elim
  | some x y h =>
    simp only [division,Point.xCoord_some,Point.yCoord_some]
    exact Point.sq_xCoord_add_sub_add_evalEval_polynomialX_div H a h
      (mt (Point.some_add_self_eq_zero_iff h).mpr n) r

end OldUnit
end
end CasselsRelations.Arith
