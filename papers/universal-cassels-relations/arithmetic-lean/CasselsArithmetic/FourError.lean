module

public import CasselsArithmetic.FourRecover

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {K : Type} [Field K] [CharZero K] {W V : WeierstrassCurve K}
  [W.IsElliptic] [V.IsElliptic] (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => Isogeny.Hom.KerCoeff (ofIsogeny ψ)
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)

omit [CharZero K] in
include d in
theorem recover_error (z : Z1 G (W.TorsionCoeff ψ.degree))
    (P : V.PointCoeff) (l : ∀ g : G, (2:ℕ) • (g • P - P) = π₂ (z.val g).val) :
    ∃ a : Z1 G L, ∀ g : G, (a.val g).val = (z.val g).val - (g • π₁ P - π₁ P) := by
  let w := fun g : G => (z.val g).val - (g • π₁ P - π₁ P)
  have c : Continuous w := by
    exact ((continuous_of_discreteTopology (f:=fun p : W.TorsionCoeff ψ.degree => p.val)).comp
      (mem_Z1_iff.mp z.property).1).sub ((continuous_id.smul continuous_const).sub continuous_const)
  have k (g h : G) : w (g*h) = g • w h + w g := by
    dsimp only [w]
    rw [(mem_Z1_iff.mp z.property).2,AddSubgroup.coe_add,coe_smul_torsionCoeff,
      smul_sub,smul_sub,mul_smul]
    abel
  have p (g : G) : w g ∈ (ofIsogeny ψ).kerCoeffIncl.toAddMonoidHom.range := by
    have t : π₂ (w g) = 0 := by
      dsimp only [w]
      rw [map_sub,← map_smul π₁,← map_sub π₁,comp ψ d,l,sub_self]
    exact ⟨⟨w g,t⟩,Isogeny.Hom.kerCoeffIncl_apply _⟩
  obtain ⟨a,u⟩ := coef_Z1 (ofIsogeny ψ).kerCoeffIncl.toAddMonoidHom
    (fun _ _ eq => Subtype.ext (by simpa using eq)) (fun g t => by simp) w c k p
  exact ⟨a,fun g => by simpa using u g⟩

omit [CharZero K] in
theorem error_image (z : Z1 G (W.TorsionCoeff ψ.degree)) (a : Z1 G L)
    (U : W.PointCoeff) (r : ∀ g : G, (a.val g).val = (z.val g).val - (g • U - U)) :
    kernelClass ψ (H1pi _ _ a) = explicitCoeff1 _ _ (W.torsionCoeffIncl ψ.degree)
      continuous_of_discreteTopology (H1pi _ _ z) := by
  rw [kernelClass,QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,
    explicitCoeff1_mk,explicitCoeff1_mk,eq_comm,← sub_eq_zero]
  erw [← map_sub (H1pi G W.PointCoeff),QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff]
  refine ⟨U,fun g => ?_⟩
  simp only [AddSubgroup.coe_sub,Pi.sub_apply]
  erw [cocyclesMap1_apply,cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply,
    Isogeny.Hom.kerCoeffIncl_apply]
  change _ = (z.val g).val - (a.val g).val
  rw [r,sub_sub_cancel]

end MS

end
end CasselsRelations.Arith
