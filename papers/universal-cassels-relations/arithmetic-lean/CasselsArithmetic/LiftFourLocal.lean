module

public import CasselsArithmetic.LiftFourMap

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LiftFour
open Delta FourLift Absolute
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {τ : Places}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "W" => Z1 G M
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "S₄" => X.selmerGroup (L := Loc) τ 4
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- Local conditions on the four-cocycle itself, at all places. -/
def Everywhere (τ : Places) {x : Z} (f : Lift x) : Prop :=
  ∀ v, (Quarta.loc (τ v) f).onCurve (FourLift.identity _)

theorem criterion {x : Z} (f : Lift x) : H1pi _ _ f.a ∈ S₄ ↔ Everywhere τ f := by
  rw [X.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ
    (show IsUnit ((4:ℕ) : ℚ) by norm_num)]
  refine ⟨fun e v => restricted _ _ _ (e v), fun e v => ?_⟩
  rw [← loc_class]
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,
    explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  obtain ⟨P,k⟩ := e v
  refine ⟨P,fun g => ?_⟩
  erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply]
  exact (k g).symm

theorem reduced {x : Z} {f : Lift x} (e : Everywhere τ f) : H1pi _ _ x ∈ S := by
  apply (X.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ
    (two_unit ℚ)).mpr
  intro v
  rw [← local_class,← FourLift.ordinary]
  exact lower _ _ (e v)

/-- The actual Selmer homomorphism at successive levels. -/
def project (X : WeierstrassCurve ℚ) [X.IsElliptic] (τ : Places) :
    X.selmerGroup (L := Loc) τ 4 →+ X.selmerGroup (L := Loc) τ 2 :=
  (down.comp (X.selmerGroup (L := Loc) τ 4).subtype).codRestrict _ (by
    intro q
    change down q.val ∈ _
    obtain ⟨z,h⟩ := QuotientAddGroup.mk'_surjective _ q.val
    change H1pi _ _ z = _ at h
    rw [← h,projected]
    apply reduced (f := via z)
    exact (criterion _).mp (show H1pi _ _ z ∈ _ by rw [h]; exact q.property))

end LiftFour
end
end CasselsRelations.Arith
