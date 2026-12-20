module

public import CasselsArithmetic.MiddlePatchCharacter
public import CasselsArithmetic.MiddlePatchResidual
public import CasselsArithmetic.MiddlePatchReplace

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


variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

theorem exact_of_two [Finite Sp] (i : Function.Injective (shaForm ψ τ d s))
    (onto : Function.Surjective (selmerReads ψ τ d s))
    (right : ∀ a : (∀ i, ScalarPatch.Raw ψ i), ScalarPatch.Finitely ψ a → ScalarPatch.KilledBy ψ τ d a →
      ∃ z : rawKernel ψ.dual, ∀ v, ScalarPatch.forget ψ v ((a - ScalarPatch.diag ψ τ z) v) = 0) :
    Exact W τ := by
  intro w f k
  obtain ⟨z,hz⟩ := right _ (quotient_finite ψ d w f) (quotient_zero ψ τ d w k)
  obtain ⟨x,b,e⟩ := residual ψ τ d w z hz
  obtain ⟨a,c⟩ := remove_global τ w f k x
  obtain ⟨g,h⟩ := replace τ _ _ e a c
  exact finish τ w _ x e (left_patch ψ τ d s i onto b g h)

end MiddlePatch
end
end CasselsRelations.Arith
