module

public import CasselsArithmetic.LocalTuple

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places)

/-- Localization modulo Kummer images. A single global correction
acts on the whole tuple, including the real and dyadic components. -/
def diagonal (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :
    rawKernel ψ →+ ∀ v, LocalError ψ v :=
  AddMonoidHom.pi fun v =>
    (mk' (ψ.baseChange (Loc v)).kummerMap.range).comp (ψ.kerRes (τ v))

theorem correct_iff {z : rawMiddle ψ} {a} (ha : Represents ψ τ z a) (b : rawKernel ψ) :
    z - rawIn ψ b ∈ W.selmerGroup (L := Loc) τ ψ.degree ↔ diagonal ψ τ b = tupleClass ψ a := by
  rw [W.mem_selmerGroup_iff (L := Loc) τ,W.mem_shafarevichTateGroup_iff (L := Loc) τ,funext_iff]
  apply forall_congr'
  intro v
  change W.pointRes (τ v) (pointClass ψ (z - rawIn ψ b)) = 0 ↔
    mk' (ψ.baseChange (Loc v)).kummerMap.range (ψ.kerRes (τ v) b) =
      mk' (ψ.baseChange (Loc v)).kummerMap.range (a v)
  have e : W.pointRes (τ v) (pointClass ψ (rawIn ψ b)) =
      kernelClass (ψ.baseChange (Loc v)) (ψ.kerRes (τ v) b) :=
    (congrArg (W.pointRes (τ v))
      (ψ.explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff b)).trans
      (ψ.pointRes_kerCoeffIncl (τ v) b)
  have eq := map_sub ((W.pointRes (τ v)).comp (pointClass ψ)) z (rawIn ψ b)
  refine Iff.trans (iff_of_eq (congrArg (· = 0) eq)) ?_
  refine sub_eq_zero.trans (Iff.trans ?_ (error_eq (ψ.baseChange (Loc v))
    (ψ.kerRes (τ v) b) (a v)).symm)
  exact ⟨fun h => e.symm.trans (h.symm.trans (ha v).symm),
         fun h => (ha v).symm.trans (h.symm.trans e.symm)⟩

theorem raw_exact (z : rawMiddle ψ) :
    rawOut ψ z = 0 ↔ ∃ b, rawIn ψ b = z := by
  rw [rawOut,← AddMonoidHom.mem_ker,← ψ.range_explicitCoeff1_kerCoeffToTorsionCoeff]
  rfl

theorem patch_iff (d : ψ.degree = 2) (x : ψ.dual.selmerGroup (L := Loc) τ)
    {z : rawMiddle ψ} (hz : rawOut ψ z = x.val) {a} (ha : Represents ψ τ z a) :
    obstruction ψ τ d x = 0 ↔ tupleClass ψ a ∈ (diagonal ψ τ).range := by
  rw [obstruction_exact ψ τ d x]
  constructor
  · rintro ⟨y,rfl⟩
    have w : rawOut ψ (z-y.val) = 0 := by
      rw [map_sub,hz,sub_eq_zero]
      exact ψ.coe_selmerGroupTorsionToDual (L := Loc) τ y
    obtain ⟨b,hb⟩ := (raw_exact ψ _).mp w
    exact ⟨b,(correct_iff ψ τ ha b).mp (by rw [hb,sub_sub_cancel];exact y.property)⟩
  · rintro ⟨b,hb⟩
    let y : W.selmerGroup (L := Loc) τ ψ.degree :=
      ⟨z-rawIn ψ b,(correct_iff ψ τ ha b).mpr hb⟩
    refine ⟨y,Subtype.ext ((ψ.coe_selmerGroupTorsionToDual (L := Loc) τ y).trans ?_)⟩
    change rawOut ψ (z - rawIn ψ b) = _
    rw [map_sub,(raw_exact ψ _).mpr ⟨b,rfl⟩,sub_zero,hz]

/-- Includes the possibility that a raw H¹ lift is itself obstructed. -/
theorem two_stage (d : ψ.degree = 2) (x : ψ.dual.selmerGroup (L := Loc) τ) :
    obstruction ψ τ d x = 0 ↔
      ∃ z, rawOut ψ z = x.val ∧ ∃ a, Represents ψ τ z a ∧
        tupleClass ψ a ∈ (diagonal ψ τ).range := by
  constructor
  · intro e
    obtain ⟨y,hy⟩ := (obstruction_exact ψ τ d x).mp e
    have hz : rawOut ψ y.val = x.val :=
      (ψ.coe_selmerGroupTorsionToDual (L := Loc) τ y).symm.trans (congrArg Subtype.val hy)
    obtain ⟨a,ha⟩ := local_tuple ψ τ x y.val hz
    exact ⟨y.val,hz,a,ha,(patch_iff ψ τ d x hz ha).mp e⟩
  · rintro ⟨_,hz,_,ha,h⟩
    exact (patch_iff ψ τ d x hz ha).mpr h

end
end CasselsRelations.Arith
