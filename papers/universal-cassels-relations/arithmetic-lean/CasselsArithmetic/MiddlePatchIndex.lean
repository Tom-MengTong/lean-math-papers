module

public import CasselsArithmetic.MiddlePatchLocal
public import CasselsArithmetic.MiddleRestriction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane Filter
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "Sq" => W.selmerGroup (L := Loc) τ 2
local notation "Sm" => ψ.selmerGroup (L := Loc) τ
local notation "Sp" => ψ.dual.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

omit [W.IsElliptic] in
theorem idx_selmer {m : ℕ} (e : m = 2) (z : Coh W m) :
    idx W e z ∈ Sq ↔ z ∈ W.selmerGroup (L := Loc) τ m := by
  subst m
  rfl

theorem promote_selmer (x : Sm) : promote ψ d x.val ∈ Sq := by
  rw [promote,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,idx_selmer]
  have hx := (ψ.selmerGroupToTorsion (L := Loc) τ x).property
  erw [ψ.coe_selmerGroupToTorsion (L := Loc) τ x] at hx
  exact hx

theorem reduce_selmer (x : Sq) : reduce ψ d x.val ∈ Sp := by
  obtain ⟨z,hz⟩ := (idx W d).surjective x.val
  have m := (idx_selmer τ d z).mp (hz.symm ▸ x.property)
  have hy := (ψ.selmerGroupTorsionToDual (L := Loc) τ ⟨z,m⟩).property
  erw [ψ.coe_selmerGroupTorsionToDual (L := Loc) τ ⟨z,m⟩] at hy
  rw [← hz,reduce,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
  exact hy

theorem promote_res (x : rawKernel ψ) (i : Place) :
    W.torsionRes (τ i) 2 (promote ψ d x) =
      promote (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d) (ψ.kerRes (τ i) x) := by
  change W.torsionRes (τ i) 2 (idx W d (rawIn ψ x)) = _
  rw [idx_loc,middle_in]
  rfl

theorem reduce_res (x : Coh W 2) (i : Place) :
    reduce (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d) (W.torsionRes (τ i) 2 x) =
      rightRes ψ (τ i) (reduce ψ d x) := by
  obtain ⟨z,rfl⟩ := (idx W d).surjective x
  rw [idx_loc,reduce,reduce,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]
  exact (middle_out ψ (τ i) z).symm

end MiddlePatch
end
end CasselsRelations.Arith
