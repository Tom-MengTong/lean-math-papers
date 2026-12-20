module

public import CasselsArithmetic.ScalarPatchReciprocity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "B" => ψ.dual.selmerGroup (L := Loc) τ
local notation "A" => ψ.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Delta Filter

theorem finite (a : ∀ v, Raw ψ v) (e : Finitely ψ a) (y : A) :
    Function.HasFiniteSupport (MS.finiteInv (cups ψ τ d a y)) := by
  apply (eventually_cofinite.mp e).subset
  intro p hp he
  exact hp ((ExactSum.finite_zero _ p).mpr (at_kummer ψ τ d a y _ he))

theorem normalize (a : ∀ v, Raw ψ v) (h : Finitely ψ a) (k : KilledBy ψ τ d a)
    (z : rawKernel ψ.dual) :
    Finitely ψ (a - diag ψ τ z) ∧ KilledBy ψ τ d (a - diag ψ τ z) := by
  have m : Finitely ψ (a - diag ψ τ z) := by
    filter_upwards [h,diagonal_finite ψ τ z] with p i j
    rw [Pi.sub_apply,map_sub,i,j,sub_zero]
  refine ⟨m,fun y => ?_⟩
  have e : cups ψ τ d (a - diag ψ τ z) y + cups ψ τ d (diag ψ τ z) y = cups ψ τ d a y := by
    funext v
    simp only [Pi.add_apply,cups,← map_add,Pi.sub_apply,sub_add_cancel]
  have l := ExactSum.total_add (finite ψ τ d _ m y) (finite ψ τ d _ (diagonal_finite ψ τ z) y)
  rw [e,k y,reciprocity ψ τ d z y,add_zero] at l
  exact l.symm

end ScalarPatch
end
end CasselsRelations.Arith
