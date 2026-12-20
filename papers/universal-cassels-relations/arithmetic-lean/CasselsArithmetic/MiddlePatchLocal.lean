module

public import CasselsArithmetic.MiddlePatchArrows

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

variable [DecidableEq K]

theorem promoted (a : rawKernel φ) :
    promote φ e a ∈ (X.kummerMap 2 (two_unit K)).range ↔ a ∈ φ.kummerMap.range := by
  let u : IsUnit (φ.degree : K) := by rw [e];exact two_unit K
  rw [promote,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    idx_kummer e u,WeierstrassCurve.range_kummerMap,Isogeny.range_kummerMap,
    AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,φ.explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff]

theorem comes_from_left (w : Coh X 2) (h : reduce φ e w ∈ φ.dual.kummerMap.range) :
    ∃ a : rawKernel φ, w - promote φ e a ∈ (X.kummerMap 2 (two_unit K)).range := by
  obtain ⟨z,rfl⟩ := (idx X e).surjective w
  rw [reduce,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply] at h
  obtain ⟨P,g⟩ := h
  let u : IsUnit (φ.degree : K) := by rw [e];exact two_unit K
  have h' : z - X.kummerMap φ.degree u P ∈
      (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology).range := by
    rw [φ.range_explicitCoeff1_kerCoeffToTorsionCoeff,AddMonoidHom.mem_ker,map_sub,
      φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap,g,sub_self]
  obtain ⟨a,g'⟩ := h'
  refine ⟨a,?_⟩
  rw [promote,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,← map_sub,g',
    sub_sub_cancel,idx_kummer e u]
  exact ⟨P,rfl⟩

end MiddlePatch
end
end CasselsRelations.Arith
