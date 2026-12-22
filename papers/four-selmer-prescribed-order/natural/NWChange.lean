import NWModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients

/-! The geometric isomorphism from a curve to its quadratic twist. -/
open WeierstrassCurve
open scoped Classical
noncomputable section
namespace FourSelmer.Twist
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
  {d : K} {u : (SeparableClosure K)ˣ}

local notation "L" => SeparableClosure K

lemma baseEq (hu : (u : L)^2 = algebraMap K L d) :
    W.baseChange L = change (W.baseChange L) u • (model W d).baseChange L := by
  change W.map (algebraMap K L) = _ • (model W d).map (algebraMap K L)
  rw [map_model, ← hu]
  exact (change_eq (W.baseChange L) u).symm

def geom (hu : (u : L)^2 = algebraMap K L d) :
    (W.baseChange L).toAffine.Point ≃+ ((model W d).baseChange L).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point) (baseEq W hu)).trans
    (Affine.Point.addEquivVariableChange _ _)

def lift (hu : (u : L)^2 = algebraMap K L d) :
    W.PointCoeff ≃+ (model W d).PointCoeff :=
  (W.pointCoeffEquiv.symm.trans (geom W hu)).trans (model W d).pointCoeffEquiv

lemma geom_some (hu : (u : L)^2 = algebraMap K L d) {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y) :
    ∃ h', geom W hu (.some x y h) = .some ((u:L)^2 * x + 0)
      ((u:L)^3*y + (u:L)^2*((u:L)*algebraMap K L W.a₁/2)*x +
        (u:L)^3*algebraMap K L W.a₃/2) h' := by
  rw [geom,AddEquiv.trans_apply,AddEquiv.cast_apply,Affine.Point.cast_some (baseEq W hu),
    Affine.Point.coe_addEquivVariableChange,Affine.Point.equivVariableChange_some]
  exact ⟨_,rfl⟩

#print axioms geom_some
end FourSelmer.Twist
