module

public import CasselsArithmetic.DeltaRestrict
public import CasselsArithmetic.DeltaKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourLift
open Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "W" => X.TorsionCoeff 4
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

def identity (X : WeierstrassCurve K) : Mark X X :=
  ⟨AddEquiv.refl _, fun _ _ => rfl⟩

theorem ordinary [DecidableEq K] (x : Z1 G V) :
    point (identity X) x ↔ H1pi _ _ x ∈ (X.kummerMap 2 (two_unit K)).range := by
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,
    explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  constructor
  · rintro ⟨P,h⟩
    refine ⟨P,fun g => ?_⟩
    erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply]
    exact (h g).symm
  · rintro ⟨P,h⟩
    refine ⟨P,fun g => ?_⟩
    have e := h g
    erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply] at e
    exact e.symm

variable {Y : WeierstrassCurve ℚ} [Y.IsElliptic] (τ : Places)
local notation "S" => WeierstrassCurve.selmerGroup Y (L := Loc) τ 2
variable {z : Z1 (AbsoluteGaloisGroup ℚ) (Y.TorsionCoeff 2)}

theorem kummer (s : S) (e : H1pi _ _ z = s.val) (v : Place) :
    point (identity (Y⁄(Loc v))) (localRep (τ v) z) := by
  rw [ordinary,local_class,e]
  exact ((Y.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ
    (two_unit ℚ)).mp s.property) v

theorem local_lift (s : S) (e : H1pi _ _ z = s.val) (v : Place) :
    ∃ a : Lift (localRep (τ v) z), a.onCurve (identity (Y⁄(Loc v))) :=
  exists_lift _ (kummer τ s e v)

end FourLift
end
end CasselsRelations.Arith
