module

public import CasselsArithmetic.CharacterLiftForm
public import CasselsArithmetic.CharacterLiftFunctional

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace CharacterLift
open Primes CasselsRelations.Frame
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
  (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
local notation "Sel" => ψ.dual.selmerGroup (L := Loc) τ
local notation "H₀" => right_of_real ψ τ d s
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

theorem resolve [Finite Sel] (i : Function.Injective (shaForm ψ τ d s))
    (onto : Function.Surjective (selmerReads ψ τ d s))
    (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (k : AwayZero ψ (tupleClass ψ b))
    (zero : ∀ y : Sel, y ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range →
      Delta.total (MS.cups ψ τ d b y) = 0) :
    ∃ z : rawMiddle ψ, ∃ c : (∀ i, rawKernel (ψ.baseChange (Loc i))), Represents ψ τ z c ∧
      tupleClass ψ b - tupleClass ψ c ∈ (diagonal ψ τ).range := by
  have h (y : Sel) (p : y ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
      test ψ τ d (tupleClass ψ b) y = 0 := by
    apply ZMod.toRatAddCircle_injective 2
    rw [← total_value ψ τ d s b k y,zero y p,map_zero]
  obtain ⟨x,eq⟩ := represent ψ τ d s i _ h
  obtain ⟨z,u⟩ := global_lift ψ τ d x
  obtain ⟨c,t⟩ := local_tuple ψ τ x z u
  refine ⟨z,c,t,equal_test ψ τ d s onto k (tuple_cofinite ψ τ t) ?_⟩
  intro y
  rw [eq y,fullTate_lift ψ τ d H₀ x y u t,test_value ψ τ d (tuple_cofinite ψ τ t)]

end CharacterLift
end
end CasselsRelations.Arith
