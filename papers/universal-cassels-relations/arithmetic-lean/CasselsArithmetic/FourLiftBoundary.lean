module

public import CasselsArithmetic.DeltaRestrict
public import CasselsArithmetic.BitHasseCocycle

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourLift
open Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "W" => X.TorsionCoeff 4
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

theorem half (y : V) : ∃ z : W, (2:ℕ) • z = up X y := by
  obtain ⟨p,t⟩ := (X.kummerShortExact 2 (two_unit K)).proj_surjective y.val
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at t
  have e : (4:ℕ) • p = 0 := by
    rw [show (4:ℕ) = 2*2 by rfl,mul_smul,t]
    exact AddSubgroup.torsionBy.nsmul_iff.mp y.property
  exact ⟨⟨p,AddSubgroup.torsionBy.nsmul_iff.mpr e⟩,Subtype.ext t⟩

theorem raise (x : Z1 G V) : Nonempty (Raised x) := by
  choose k t using fun y : V => half y
  exact ⟨⟨_, (continuous_of_discreteTopology (f:=k)).comp
    (mem_Z1_iff.mp x.property).1,fun σ => t (x.val σ)⟩⟩

variable (f : Raised x)
omit [CharZero K] [X.IsElliptic]
theorem boundary_eq (s t : G) :
    up X (boundary f s t) = s • f.f t - f.f (s*t) + f.f s := rfl

theorem boundary_cont :
    Continuous (fun p : G × G => boundary f p.1 p.2) := by
  let d := fun p : G × G => p.1 • f.f p.2 - f.f (p.1*p.2) + f.f p.1
  have j : Continuous d :=
    ((continuous_fst.smul (f.cont.comp continuous_snd)).sub
      (f.cont.comp (continuous_fst.mul continuous_snd))).add (f.cont.comp continuous_fst)
  have e : (fun p : G × G => boundary f p.1 p.2) = Function.invFun (up X) ∘ d :=
    funext fun p => (Function.leftInverse_invFun (inj X) (boundary f p.1 p.2)).symm
  rw [e]
  exact continuous_of_discreteTopology.comp j

def obstruction (f : Raised x) : Z2 G V :=
  ⟨fun p => boundary f p.1 p.2,mem_Z2_iff.mpr ⟨boundary_cont f,by
    intro s t u
    apply inj X
    have a (y : V) : up X (s • y) = s • up X y := rfl
    dsimp only
    rw [map_add,map_add,a,boundary_eq,boundary_eq,boundary_eq,boundary_eq,
      smul_add,smul_sub,mul_smul,mul_assoc]
    abel⟩⟩

theorem adjust (d : G → V) (c : Continuous d)
    (a : ∀ g h, g • d h - d (g*h) + d g = (obstruction f).val (g,h)) :
    Nonempty (Lift x) := by
  let z := fun g => f.f g - up X (d g)
  have e : z ∈ Z1 G W := by
    refine mem_Z1_iff.mpr ⟨f.cont.sub (continuous_of_discreteTopology.comp c),?_⟩
    intro g h
    have m := congrArg (up X) (a g h)
    change up X _ = up X (boundary f g h) at m
    rw [map_add,map_sub,show up X (g • d h) = g • up X (d h) from rfl,boundary_eq] at m
    dsimp [z]
    rw [smul_sub]
    apply sub_eq_zero.mp
    exact Eq.trans (by abel : _ = (g • up X (d h) - up X (d (g*h)) + up X (d g)) -
      (g • f.f h - f.f (g*h) + f.f g)) (sub_eq_zero.mpr m)
  refine ⟨⟨⟨z,e⟩,fun s => ?_⟩⟩
  change (2:ℕ) • (f.f s - up X (d s)) = _
  have a : (2:ℕ) • d s = 0 :=
    Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (d s).property)
  rw [smul_sub,f.twice,← map_nsmul,a,map_zero,sub_zero]

end FourLift
end
end CasselsRelations.Arith
