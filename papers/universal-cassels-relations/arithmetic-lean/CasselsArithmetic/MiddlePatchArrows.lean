module

public import CasselsArithmetic.PlaneError
public import CasselsArithmetic.LocalBoundary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] [CharZero K] {X Y : WeierstrassCurve K}
  [X.IsElliptic] [Y.IsElliptic] (φ : Isogeny X.toAffine Y.toAffine)
  (e : φ.degree = 2)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000

def promote : rawKernel φ →+ Coh X 2 :=
  (idx X e).toAddMonoidHom.comp (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff
    continuous_of_discreteTopology)

def reduce : Coh X 2 →+ rawKernel φ.dual :=
  (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology).comp
    (idx X e).symm.toAddMonoidHom

theorem promote_reduce (u : IsUnit (φ.degree : K)) (a : rawKernel φ) (y : Coh X 2) :
    X.torsionWeilBrauerPairing 2 (two_unit K) (promote φ e a) y =
      φ.kerWeilBrauerPairing u a (reduce φ e y) := by
  obtain ⟨z,rfl⟩ := (idx X e).surjective y
  rw [promote,reduce,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply,
    idx_cup e u,φ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]

theorem boundary (w : Coh X 2) :
    φ.torsionShortExact.explicitDelta1 (reduce φ e w) = 0 :=
  (delta_iff φ _).mpr ⟨(idx X e).symm w,rfl⟩

variable [DecidableEq K]

theorem reduce_kummer {w : Coh X 2} (hw : w ∈ (X.kummerMap 2 (two_unit K)).range) :
    reduce φ e w ∈ φ.dual.kummerMap.range := by
  obtain ⟨z,rfl⟩ := (idx X e).surjective w
  let u : IsUnit (φ.degree : K) := by rw [e];exact two_unit K
  obtain ⟨P,rfl⟩ := (idx_kummer e u z).mp hw
  exact ⟨P,by
    rw [reduce,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply,
      φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap]⟩

end MiddlePatch
end
end CasselsRelations.Arith
