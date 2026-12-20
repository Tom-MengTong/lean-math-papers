module

public import CasselsArithmetic.QuartaBuild
public import CasselsArithmetic.DeltaRestrict

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quarta
open Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve ℚ} [X.IsElliptic]
    (a : X.a₁ = 0) (b : X.a₃ = 0)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "C" => SeparableClosure ℚ
local notation "L" => SeparableClosure K
local notation "Y" => (X⁄K)
set_option maxHeartbeats 1800000

omit [X.IsElliptic] in
theorem lift_change (T P : X.PointCoeff) :
    ι (liftVal T P) = liftVal (X.pointCoeffBaseChange ι T) (X.pointCoeffBaseChange ι P) := by
  let π := (Y).pointCoeffEquiv.symm.toAddMonoidHom.comp
    ((X.pointCoeffBaseChange ι).comp X.pointCoeffEquiv.toAddMonoidHom)
  have act (p : (X⁄C).toAffine.Point) : π p = (Y).pointCoeffEquiv.symm
      (X.pointCoeffBaseChange ι (X.pointCoeffEquiv p)) := rfl
  have h (x y : C) (f : (X⁄C).toAffine.Nonsingular x y) :
      ∃ k, π (.some x y f) = .some (ι x) (ι y) k := by
    erw [act,pointCoeffBaseChange_pointCoeffEquiv_some,AddEquiv.symm_apply_apply]
    exact ⟨_,rfl⟩
  have eq (t : ℚ) : algebraMap K L (algebraMap ℚ K t) = ι (algebraMap ℚ C t) := by
    rw [← IsScalarTower.algebraMap_apply,ι.commutes]
  unfold liftVal
  simpa only [act,AddEquiv.apply_symm_apply] using!
    (Quartic.transfer ι.toRingHom π h (eq X.a₂) (eq X.a₄)
      (X.pointCoeffEquiv.symm T) (X.pointCoeffEquiv.symm P)).symm

def loc (f : Lift x) : Lift (localRep ι x) where
  a := cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap ι) (X.torsionCoeffBaseChange ι 4)
    continuous_of_discreteTopology (X.torsionCoeffBaseChange_smul ι 4) f.a
  twice g := by
    erw [cocyclesMap1_apply,← map_nsmul,f.twice,← up_base]
    unfold localRep
    erw [cocyclesMap1_apply]

end Quarta
end
end CasselsRelations.Arith
