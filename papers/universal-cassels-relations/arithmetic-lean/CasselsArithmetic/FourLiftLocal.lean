module

public import CasselsArithmetic.FourLiftBoundary
public import CasselsArithmetic.BitHasseLocal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourLift
open Delta BitHasse
variable {X : WeierstrassCurve ℚ} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
    (f : Raised x) (τ : Places) (v : Place)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "K" => Loc v
local notation "H" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "π" => atTwo (τ v) X
local notation "ρ" => absoluteGaloisGroupMap (τ v)
local notation "π₄" => atFour (τ v) X
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

theorem local_boundary (s t : H) :
    π ((obstruction f).val (ρ s,ρ t)) = boundary (localRaised (τ v) f) s t := by
  apply inj (X⁄K)
  change up _ (X.torsionCoeffBaseChange (τ v) 2 (boundary f (ρ s) (ρ t))) = _
  rw [up_base,boundary_eq,boundary_eq,map_add,map_sub]
  erw [X.torsionCoeffBaseChange_smul (τ v) 4 s _,← map_mul (absoluteGaloisGroupMap (τ v))]
  rfl

theorem local_exact (a : Lift (localRep (τ v) x)) :
    At τ (obstruction f) v := by
  let d := residual a (localRaised (τ v) f)
  have e (s) : up (X⁄K) (d s) = (localRaised (τ v) f).f s - a.a.val s := rfl
  have c : Continuous d := by
    have i : d = Function.invFun (up (X⁄K)) ∘
        (fun s => (localRaised (τ v) f).f s - a.a.val s) :=
      funext fun s => (Function.leftInverse_invFun (inj (X⁄K)) (d s)).symm
    rw [i]
    exact continuous_of_discreteTopology.comp
      ((localRaised (τ v) f).cont.sub (mem_Z1_iff.mp a.a.property).1)
  refine ⟨(π).symm ∘ d,continuous_of_discreteTopology.comp c,?_⟩
  intro s t
  apply (atTwo (τ v) X).injective
  have j (y : V) : π (ρ s • y) = s • π y :=
    X.torsionCoeffBaseChange_smul (τ v) 2 s y
  rw [map_add,map_sub,j,local_boundary]
  simp only [Function.comp_apply,AddEquiv.apply_symm_apply]
  apply inj (X⁄K)
  rw [map_add,map_sub,show up (X⁄K) (s • d t) = s • up (X⁄K) (d t) from rfl,
    e,e,e,boundary_eq,smul_sub,(mem_Z1_iff.mp a.a.property).2]
  abel

end FourLift
end
end CasselsRelations.Arith
