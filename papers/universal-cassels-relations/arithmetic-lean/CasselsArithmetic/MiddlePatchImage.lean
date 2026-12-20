module

public import CasselsArithmetic.MiddlePatchIndex
public import CasselsArithmetic.MiddlePatchSupport
public import CasselsArithmetic.CTSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane LiftFour Filter
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "Sq" => W.selmerGroup (L := Loc) τ 2
local notation "Sm" => ψ.selmerGroup (L := Loc) τ
local notation "Sp" => ψ.dual.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000


def image (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) : Errors W :=
  fun i => promote (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d) (b i)

theorem away (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (e : Restricted (image ψ d b)) :
    AwayZero ψ (tupleClass ψ b) := by
  filter_upwards [e] with p hp
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ((promoted (ψ.baseChange (Loc (fp p))) ((local_degree ψ _).trans d) (b _)).mp hp)

theorem compare (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (z : rawMiddle ψ) (y : Sp)
    (e : rawOut ψ z = y.val) :
    cups W τ (image ψ d b) (idx W d z) = MS.cups ψ τ d b y := by
  funext i
  rw [cups,image,MS.cups,localArgument_val,← e,idx_loc,middle_out,
    promote_reduce _ _ (placeUnit ψ d i)]
  rw [reduce,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]

theorem left_zero (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (h : Orthogonal τ (image ψ d b)) (y : Sp)
    (p : y ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
    Delta.total (MS.cups ψ τ d b y) = 0 := by
  obtain ⟨z,rfl⟩ := p
  have m := (idx_selmer τ d z.val).mpr z.property
  rw [← compare ψ τ d b z.val _ (ψ.coe_selmerGroupTorsionToDual (L := Loc) τ z).symm]
  exact h ⟨_,m⟩

end MiddlePatch
end
end CasselsRelations.Arith
