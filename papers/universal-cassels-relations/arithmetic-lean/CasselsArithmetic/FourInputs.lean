module

public import CasselsArithmetic.FourRestriction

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
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)


/-- Realization of an ordinary Selmer class by a cocycle, viewed as a
function with values in the full geometric point group. -/
def Presents {m : ℕ} (V : WeierstrassCurve ℚ) [V.IsElliptic] (τ : Places)
    (x : V.selmerGroup (L := Loc) τ m) (f : G → V.PointCoeff) : Prop :=
  ∃ c : Z1 G (V.TorsionCoeff m), H1pi _ _ c = x.val ∧ ∀ g, (c.val g).val = f g

theorem on_right (x : ψ.dual.selmerGroup (L := Loc) τ) (b : Z1 G R)
    (e : H1pi _ _ b = x.val) :
    Presents V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (fun g => (b.val g).val) := by
  unfold Presents
  erw [ψ.dual.coe_selmerGroupToTorsion (L:=Loc) τ x,← e,QuotientAddGroup.mk'_apply,explicitCoeff1_mk]
  refine ⟨_,rfl,fun g => ?_⟩
  erw [cocyclesMap1_apply,Isogeny.coe_kerCoeffToTorsionCoeff]
  rfl

theorem on_left (x : ψ.dual.selmerGroup (L := Loc) τ) (z : Z1 G (W.TorsionCoeff ψ.degree))
    (e : rawOut ψ (H1pi _ _ z) = x.val) :
    Presents V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (fun g => π₂ (z.val g).val) := by
  rw [rawOut,QuotientAddGroup.mk'_apply,explicitCoeff1_mk] at e
  have eq (b : Z1 G R) (h : H1pi _ _ b = x.val)
      (k : ∀ g, (b.val g).val = π₂ (z.val g).val) :
      Presents V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (fun g => π₂ (z.val g).val) :=
    (funext k : (fun g => (b.val g).val) = _ ) ▸ on_right ψ τ x b h
  refine eq _ e ?_
  intro g
  erw [cocyclesMap1_apply,Isogeny.coe_torsionCoeffToDualKerCoeff]
  rfl

end MS

end
end CasselsRelations.Arith
