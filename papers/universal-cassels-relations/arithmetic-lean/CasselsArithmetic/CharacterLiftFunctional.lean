module

public import CasselsArithmetic.CharacterPatch
public import CasselsArithmetic.CTSum
public import CasselsArithmetic.DeltaTotal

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


def test (b : (∀ i, LocalError ψ i)) : Sel →+ F := ∑ᶠ p, tateTerms ψ τ d b p

theorem test_value {b : (∀ i, LocalError ψ i)} (k : AwayZero ψ b) (y : Sel) :
    test ψ τ d b y = ∑ᶠ p, tateTerms ψ τ d b p y :=
  eval_finsum y _ (finite_tests ψ τ d k)

include s in
theorem total_value (b : (∀ i, rawKernel (ψ.baseChange (Loc i)))) (k : AwayZero ψ (tupleClass ψ b)) (y : Sel) :
    Delta.total (MS.cups ψ τ d b y) =
      ZMod.toRatAddCircle 2 (test ψ τ d (tupleClass ψ b) y) := by
  have e : MS.cups ψ τ d b y .real = 0 := real_test_zero ψ τ s _ _ y
  rw [Delta.total,e,map_zero,zero_add,test_value ψ τ d k,map_finsum _ (read_support ψ τ d k y)]
  exact congrArg (fun g : Nat.Primes → AddCircle (1:ℚ) => ∑ᶠ p, g p)
    (funext (MS.finite_cup ψ τ d b y))

theorem equal_test (onto : Function.Surjective (selmerReads ψ τ d s))
    {b c : (∀ i, LocalError ψ i)} (k : AwayZero ψ b) (l : AwayZero ψ c)
    (same : ∀ y, test ψ τ d b y = test ψ τ d c y) :
    b-c ∈ (diagonal ψ τ).range := by
  have m : AwayZero ψ (b-c) := by
    filter_upwards [k,l] with p i j
    rw [Pi.sub_apply,i,j,sub_zero]
  apply (patch_by_chars ψ τ d s _ m).mpr
  intro f
  obtain ⟨y,rfl⟩ := onto f
  change (∑ᶠ p, tateTerms ψ τ d (b-c) p y) = 0
  rw [← test_value ψ τ d m]
  have eq : test ψ τ d (b-c) = test ψ τ d b - test ψ τ d c := by
    exact (congrArg (fun f : Nat.Primes → (Sel →+ F) => ∑ᶠ p, f p)
      (map_sub (tateTerms ψ τ d) b c)).trans
        (finsum_sub_distrib (finite_tests ψ τ d k) (finite_tests ψ τ d l))
  rw [eq,AddMonoidHom.sub_apply,same y,sub_self]

end CharacterLift
end
end CasselsRelations.Arith
