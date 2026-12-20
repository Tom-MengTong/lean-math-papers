module

public import CasselsArithmetic.PureSelmer
public import CasselsArithmetic.SelmerPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : ∀ v : Place, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (Loc v)) (d : ψ.degree = 2)

/-- The Selmer projection is compatible with the actual isogeny on Sha. -/
theorem sha_square (x : W.selmerGroup (L := Loc) τ ψ.degree) :
    (ψ.dual.selmerShaMap (L := Loc) τ (ψ.selmerGroupTorsionToDual τ x) :
       V.shafarevichTateGroup (L := Loc) τ) =
    (ofIsogeny ψ).shafarevichTateMap (L := Loc) τ (W.selmerShaMap τ ψ.degree x) := by
  apply Subtype.ext
  erw [ψ.dual.coe_selmerShaMap (L := Loc) τ,ψ.coe_selmerGroupTorsionToDual (L := Loc) τ,
    Isogeny.Hom.coe_shafarevichTateMap (L := Loc) τ,W.coe_selmerShaMap (L := Loc) τ]
  exact ψ.explicitCoeff1_kerCoeffIncl_torsionCoeffToDualKerCoeff x.val

/-- Restriction of the map on Sha to the subgroup killed by the degree. -/
def shaPush (ψ : Isogeny W.toAffine V.toAffine) (τ : ∀ v : Place, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (Loc v)) (d : ψ.degree = 2) :
    AddSubgroup.torsionBy (W.shafarevichTateGroup (L := Loc) τ) ψ.degree →+
      ψ.dual.shafarevichTateGroupKer (L := Loc) τ :=
  (((ofIsogeny ψ).shafarevichTateMap (L := Loc) τ).comp
    (AddSubgroup.torsionBy _ ψ.degree).subtype).codRestrict _ fun x => by
      obtain ⟨z,rfl⟩ := W.selmerShaMap_surjective (L := Loc) τ
        (m := ψ.degree) (by rw [d];exact two_unit ℚ) x
      rw [AddMonoidHom.comp_apply,AddSubgroup.coe_subtype,← sha_square]
      exact (ψ.dual.selmerShaMap (L := Loc) τ _).property

theorem push_square (x : W.selmerGroup (L := Loc) τ ψ.degree) :
    ψ.dual.selmerShaMap (L := Loc) τ (ψ.selmerGroupTorsionToDual τ x) =
      shaPush ψ τ d (W.selmerShaMap τ ψ.degree x) :=
  Subtype.ext (sha_square ψ τ x)

include d in
theorem dual_kummer_lifts (x : ψ.dual.selmerGroup (L := Loc) τ)
    (h : ψ.dual.selmerShaMap τ x = 0) :
    x ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range := by
  obtain ⟨y,hy⟩ := (ψ.dual.exact_kummerSelmerMap_selmerShaMap (L := Loc) τ x).mp h
  induction y using QuotientAddGroup.induction_on with
  | _ P =>
    refine ⟨middle ψ (L := Loc) τ d P,?_⟩
    rw [middle_image ψ (L := Loc) τ d P,← hy]
    apply Subtype.ext
    exact ((ψ.dual.coe_kummerSelmerMap (L := Loc) τ _).trans (ψ.dual.kummerClassMap_mk P)).symm

end
end CasselsRelations.Arith
