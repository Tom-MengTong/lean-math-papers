module

public import CasselsArithmetic.MiddlePatchIndex
public import CasselsArithmetic.HasseLift

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MiddlePatch
open Primes CasselsRelations.Frame Plane Filter
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "Sq" => W.selmerGroup (L := Loc) τ 2
local notation "Sm" => ψ.selmerGroup (L := Loc) τ
local notation "Sp" => ψ.dual.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

include d in
/-- A global quotient class that lifts at every place lifts globally. -/
theorem lifts (z : rawKernel ψ.dual)
    (h : ∀ v, (ψ.baseChange (Loc v)).torsionShortExact.explicitDelta1
      (rightRes ψ (τ v) z) = 0) :
    ∃ x : Coh W 2, reduce ψ d x = z := by
  have e : ψ.torsionShortExact.explicitDelta1 z = 0 := by
    apply kernel_hasse ψ τ d
    rw [map_zero]
    funext v
    change obstructionRes ψ (τ v) _ = 0
    rw [restrict_delta]
    exact h v
  obtain ⟨x,g⟩ := (delta_iff ψ z).mp e
  refine ⟨idx W d x,?_⟩
  rw [reduce,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
  exact g

theorem congruent {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {X Y : WeierstrassCurve K} [X.IsElliptic] [Y.IsElliptic]
    (φ : Isogeny X.toAffine Y.toAffine) (e : φ.degree = 2)
    (w : Coh X 2) (z : rawKernel φ.dual)
    (h : reduce φ e w - z ∈ φ.dual.kummerMap.range) :
    φ.torsionShortExact.explicitDelta1 z = 0 := by
  rw [Isogeny.range_kummerMap,AddMonoidHom.mem_ker] at h
  have m := delta_of_point φ _ h
  rwa [map_sub,boundary,zero_sub,neg_eq_zero] at m

end MiddlePatch
end
end CasselsRelations.Arith
