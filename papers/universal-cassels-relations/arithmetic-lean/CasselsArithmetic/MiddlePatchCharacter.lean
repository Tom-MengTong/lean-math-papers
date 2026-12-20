module

public import CasselsArithmetic.MiddlePatchAdd
public import CasselsArithmetic.CharacterLiftResolve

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

theorem left_patch [Finite Sp] (i : Function.Injective (shaForm ψ τ d s))
    (onto : Function.Surjective (selmerReads ψ τ d s))
    (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (e : Restricted (image ψ d b)) (k : Orthogonal τ (image ψ d b)) :
    Global τ (image ψ d b) := by
  obtain ⟨z,c,h,p⟩ := CharacterLift.resolve ψ τ d s i onto b (away ψ d b e)
    (left_zero ψ τ d b k)
  exact add ψ τ d b c z h p

end MiddlePatch
end
end CasselsRelations.Arith
