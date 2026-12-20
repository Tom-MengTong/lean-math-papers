module

public import CasselsArithmetic.MiddlePatchHasse
public import CasselsArithmetic.MiddlePatchSupport
public import CasselsArithmetic.ScalarPatchReciprocity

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


def quotient (w : Errors W) : (∀ i, ScalarPatch.Raw ψ i) :=
  fun i => reduce (ψ.baseChange (Loc i)) ((local_degree ψ _).trans d) (w i)

theorem quotient_finite (w : Errors W) (k : Restricted w) :
    ScalarPatch.Finitely ψ (quotient ψ d w) := by
  filter_upwards [k] with p hp
  unfold ScalarPatch.forget
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  exact reduce_kummer _ _ hp

theorem compatibility (w : Errors W) (y : Sm) :
    ScalarPatch.cups ψ τ d (quotient ψ d w) y =
      cups W τ w (promote ψ d y.val) := by
  funext i
  rw [cups,promote_res,symmetric_weil,promote_reduce _ _ (placeUnit ψ d i)]
  rfl

theorem quotient_zero (w : Errors W) (k : Orthogonal τ w) :
    ScalarPatch.KilledBy ψ τ d (quotient ψ d w) := by
  intro y
  rw [compatibility]
  exact k ⟨promote ψ d y.val,promote_selmer ψ τ d y⟩

end MiddlePatch
end
end CasselsRelations.Arith
