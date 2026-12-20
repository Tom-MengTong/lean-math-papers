module

public import CasselsArithmetic.ShaForm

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


/-- Both inclusions give the very same Sha class, before passing to
the quotient by the image of the other Sha group. -/
theorem sha_inclusion (x : ψ.dual.selmerGroup (L := Loc) τ) :
    (V.selmerShaMap (L := Loc) τ ψ.dual.degree
      (ψ.dual.selmerGroupToTorsion (L := Loc) τ x)).val =
    (ψ.dual.selmerShaMap (L := Loc) τ x).val := by
  apply Subtype.ext
  erw [V.coe_selmerShaMap (L := Loc) τ,ψ.dual.coe_selmerGroupToTorsion (L := Loc) τ,
    ψ.dual.coe_selmerShaMap (L := Loc) τ]
  exact ψ.dual.explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff x.val

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
  (u v : ψ.dual.shafarevichTateGroupKer (L := Loc) τ)

/-- Read the descended form on Sha(V)[ψ̂] in ℚ/ℤ. -/
def quotientValue : AddCircle (1:ℚ) :=
  ZMod.toRatAddCircle 2 (shaForm ψ τ d s
    (QuotientAddGroup.mk' (shaPush ψ τ d).range u)
    (QuotientAddGroup.mk' (shaPush ψ τ d).range v))

theorem quotient_eval (x y : ψ.dual.selmerGroup (L := Loc) τ) :
    quotientValue ψ τ d s (ψ.dual.selmerShaMap (L := Loc) τ x)
      (ψ.dual.selmerShaMap (L := Loc) τ y) =
      ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y) :=
  congrArg _ (shaForm_eval ψ τ d s x y)

end MS

end
end CasselsRelations.Arith
