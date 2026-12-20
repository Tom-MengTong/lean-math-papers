module

public import CasselsArithmetic.SelmerTest
public import CasselsArithmetic.ShaObstruction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places)

abbrev rawKernel {K : Type} [Field K] {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) :=
  H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff

abbrev rawMiddle (ψ : Isogeny W.toAffine V.toAffine) :=
  H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff ψ.degree)

abbrev rawIn (ψ : Isogeny W.toAffine V.toAffine) :=
  explicitCoeff1 _ _ ψ.kerCoeffToTorsionCoeff continuous_of_discreteTopology

abbrev rawOut (ψ : Isogeny W.toAffine V.toAffine) :=
  explicitCoeff1 _ _ ψ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology

abbrev pointClass (ψ : Isogeny W.toAffine V.toAffine) :=
  explicitCoeff1 _ _ (W.torsionCoeffIncl ψ.degree) continuous_of_discreteTopology

abbrev kernelClass {K : Type} [Field K] {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) :=
  explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology

/-- A local error representative for a global cohomology lift z. -/
def Represents (ψ : Isogeny W.toAffine V.toAffine) (τ : Places)
    (z : rawMiddle ψ) (a : ∀ v : Place, rawKernel (ψ.baseChange (Loc v))) : Prop :=
  ∀ v, kernelClass (ψ.baseChange (Loc v)) (a v) = W.pointRes (τ v) (pointClass ψ z)

theorem local_tuple (x : ψ.dual.selmerGroup (L := Loc) τ)
    (z : rawMiddle ψ) (hz : rawOut ψ z = x.val) :
    ∃ a, Represents ψ τ z a := by
  have hx := (ψ.dual.mem_selmerGroup_iff (L := Loc) τ).mp x.property
  have hp := (V.mem_shafarevichTateGroup_iff (L := Loc) τ).mp hx
  unfold Represents
  refine Classical.axiomOfChoice (r := fun v a =>
    kernelClass (ψ.baseChange (Loc v)) a = W.pointRes (τ v) (pointClass ψ z)) ?_
  intro v
  change W.pointRes (τ v) (pointClass ψ z) ∈ (kernelClass (ψ.baseChange (Loc v))).range
  rw [kernelClass,Isogeny.range_explicitCoeff1_kerCoeffIncl,AddMonoidHom.mem_ker]
  have q := hp v
  erw [← hz,rawOut,ψ.explicitCoeff1_kerCoeffIncl_torsionCoeffToDualKerCoeff,
    Isogeny.Hom.pointRes_pointH1Map,Isogeny.Hom.ofIsogeny_map,Isogeny.Hom.pointH1Map_def] at q
  exact q

theorem error_eq {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {A B : WeierstrassCurve K} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (a b : rawKernel φ) :
    mk' φ.kummerMap.range a = mk' φ.kummerMap.range b ↔ kernelClass φ a = kernelClass φ b := by
  erw [← sub_eq_zero,← map_sub (mk' φ.kummerMap.range) a b,mk'_apply,eq_zero_iff,
    Isogeny.range_kummerMap,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]

def tupleClass (ψ : Isogeny W.toAffine V.toAffine)
    (a : ∀ v : Place, rawKernel (ψ.baseChange (Loc v))) : ∀ v, LocalError ψ v :=
  fun v => mk' _ (a v)

theorem tuple_unique {z : rawMiddle ψ} {a b}
    (ha : Represents ψ τ z a) (hb : Represents ψ τ z b) : tupleClass ψ a = tupleClass ψ b := by
  funext v
  exact (error_eq _ _ _).mpr ((ha v).trans (hb v).symm)

end
end CasselsRelations.Arith
