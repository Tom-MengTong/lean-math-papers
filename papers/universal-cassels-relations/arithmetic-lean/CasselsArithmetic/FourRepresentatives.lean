module

public import CasselsArithmetic.ShaFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)

local notation "j" => ψ.dual.selmerGroupToTorsion (L := Loc) τ

include d in
/-- Any ordinary representative of a class in the image is already
line-valued. The projected coboundary has coefficients of order two. -/
theorem image_line (x : ψ.dual.selmerGroup (L := Loc) τ)
    (a : Z1 G (V.TorsionCoeff ψ.dual.degree)) (h : H1pi _ _ a = (j x).val)
    (g : G) : (ofIsogeny ψ.dual).pointCoeffMap (a.val g).val = 0 := by
  have e := (ψ.dual.exact_selmerGroupToTorsion_selmerGroupTorsionToDual
    (L := Loc) τ (j x)).mpr ⟨x,rfl⟩
  erw [← Subtype.val_inj,Isogeny.coe_selmerGroupTorsionToDual,ZeroMemClass.coe_zero,
    ← h,QuotientAddGroup.mk'_apply,explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff] at e
  obtain ⟨m,hm⟩ := e
  have t := hm g
  have k : g • m = m :=
    two_ext (ψ.dual.dual.natCard_kerCoeff_eq_degree.trans (by simp [d])) (smul_eq_zero_iff_eq g)
  rw [k,sub_self] at t
  erw [cocyclesMap1_apply] at t
  exact (ψ.dual.coe_torsionCoeffToDualKerCoeff (a.val g)).symm.trans
    (congrArg Subtype.val t.symm)

include d in
/-- Reinterpret an arbitrary ordinary representative as a Selmer
preimage. The preimage may change but its Sha class does not. -/
theorem line_preimage (x : ψ.dual.selmerGroup (L := Loc) τ)
    (ξ : G → V.PointCoeff) (h : Presents V τ (j x) ξ) :
    ∃ (u : ψ.dual.selmerGroup (L := Loc) τ) (b : Z1 G R),
      H1pi _ _ b = u.val ∧ j u = j x ∧ (fun g => (b.val g).val) = ξ := by
  obtain ⟨a,ha,r⟩ := h
  obtain ⟨b,e⟩ := coef_Z1 (ofIsogeny ψ.dual).kerCoeffIncl.toAddMonoidHom
    (fun _ _ eq => Subtype.ext (by simpa using eq)) (fun g t => by simp)
    (fun g => (a.val g).val)
    ((continuous_of_discreteTopology (f:=fun p : V.TorsionCoeff ψ.dual.degree => p.val)).comp
      (mem_Z1_iff.mp a.property).1)
    (fun g t => by rw [(mem_Z1_iff.mp a.property).2,AddSubgroup.coe_add,coe_smul_torsionCoeff])
    (fun g => ⟨⟨_,image_line ψ τ d x a ha g⟩,Isogeny.Hom.kerCoeffIncl_apply _⟩)
  have eq (g : G) : (b.val g).val = (a.val g).val := by simpa using e g
  have p : explicitCoeff1 _ _ ψ.dual.kerCoeffToTorsionCoeff continuous_of_discreteTopology
      (H1pi _ _ b) = (j x).val := by
    rw [← ha,QuotientAddGroup.mk'_apply,explicitCoeff1_mk]
    apply congrArg (H1pi _ _)
    apply Subtype.ext
    funext g
    apply Subtype.ext
    erw [cocyclesMap1_apply,Isogeny.coe_kerCoeffToTorsionCoeff]
    exact eq g
  have m := (V.mem_selmerGroup_iff (L := Loc) τ ψ.dual.degree).mp (j x).property
  rw [← p,ψ.dual.explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff] at m
  exact ⟨⟨_,(ψ.dual.mem_selmerGroup_iff (L := Loc) τ).mpr m⟩, b,rfl,
    Subtype.ext ((ψ.dual.coe_selmerGroupToTorsion (L := Loc) τ _).trans p),
    funext fun g => (eq g).trans (r g)⟩

end MS
end
end CasselsRelations.Arith
