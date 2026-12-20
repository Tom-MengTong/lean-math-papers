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

def includeTwo (X : WeierstrassCurve ℚ) : X.TorsionCoeff 2 →+[G] X.TorsionCoeff 4 where
  toFun := up X
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' _ _ := rfl

def shift {x : Z} (f : Lift x) (u : Z) : Lift x where
  a := f.a - cocyclesMap1 G V G M (ContinuousMonoidHom.id G) (includeTwo X)
    continuous_of_discreteTopology (fun g m => (includeTwo X).map_smul g m) u
  twice g := by
    have z : (2:ℕ) • (u.val g) = 0 :=
      Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (u.val g).property)
    simp only [AddSubgroup.coe_sub,Pi.sub_apply]
    erw [cocyclesMap1_apply]
    change (2:ℕ) • (f.a.val g - up X (u.val g)) = _
    rw [smul_sub,f.twice,← map_nsmul,z,map_zero,sub_zero]

omit [X.IsElliptic] in
theorem difference {x : Z} (f : Lift x) (u : Z) : diff (shift f u) f = u := by
  apply Subtype.ext
  funext g
  apply inj X
  rw [diff_eq]
  simp only [shift,AddSubgroup.coe_sub,Pi.sub_apply]
  erw [cocyclesMap1_apply]
  exact sub_sub_cancel (f.a.val g) (up X (u.val g))

variable {K : Type} [Field K] [CharZero K] {Y : WeierstrassCurve K}
  {y : Z1 (AbsoluteGaloisGroup K) (Y.TorsionCoeff 2)}

omit [CharZero K] in
theorem adjust {b : Lift y} (l : b.onCurve (FourLift.identity _))
    (a : Lift y) (e : point (FourLift.identity _) (diff b a)) :
    a.onCurve (FourLift.identity _) := by
  obtain ⟨P,j⟩ := l
  obtain ⟨Q,k⟩ := e
  refine ⟨P+Q,fun g => ?_⟩
  have r := congrArg Subtype.val (diff_eq b a g)
  rw [AddSubgroup.coe_sub] at r
  specialize j g
  specialize k g
  change (b.a.val g).val = _ at j
  change (up Y ((diff b a).val g)).val = _ at k
  change (a.a.val g).val = _
  rw [k] at r
  rw [← sub_add_cancel (a.a.val g).val (b.a.val g).val,← r,j,smul_add]
  abel

end LiftFour
end
end CasselsRelations.Arith
