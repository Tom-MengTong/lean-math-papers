module

public import CasselsArithmetic.DeltaMark

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

/-- Common four-torsion coordinates. Projection holds on cochains. -/
structure Lift (x : C) where
  a : Z1 G (X.TorsionCoeff 4)
  twice : ∀ g, (2:ℕ) • a.val g = up X (x.val g)

def Lift.onCurve {x : C} (a : Lift x) (m : Mark X Y) : Prop :=
  ∃ P : Y.PointCoeff, ∀ g : G, (m.f (a.a.val g)).val = g • P - P

structure Raised (x : C) where
  f : G → X.TorsionCoeff 4
  cont : Continuous f
  twice : ∀ g, (2:ℕ) • f g = up X (x.val g)

variable {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} (a b : Lift x) (f : Raised x)

def diff : C := by
  let d : G → X.TorsionCoeff 2 := fun g => cut (b.a.val g - a.a.val g)
    (by rw [smul_sub,a.twice,b.twice,sub_self])
  have e (g) : up X (d g) = b.a.val g - a.a.val g := rfl
  refine ⟨d,mem_Z1_iff.mpr ⟨?_,fun g h => inj X ?_⟩⟩
  · let i := Function.invFun (up X)
    have j : d = i ∘ (fun g => b.a.val g - a.a.val g) :=
      funext fun g => (Function.leftInverse_invFun (inj X) (d g)).symm
    rw [j]
    exact continuous_of_discreteTopology.comp
      ((mem_Z1_iff.mp b.a.property).1.sub (mem_Z1_iff.mp a.a.property).1)
  · have act (z) : up X (g • z) = g • up X z := rfl
    rw [e,map_add,act,e,e,(mem_Z1_iff.mp b.a.property).2,
      (mem_Z1_iff.mp a.a.property).2,smul_sub]
    abel

theorem diff_eq (g : G) :
    up X ((diff a b).val g) = b.a.val g - a.a.val g := rfl

theorem telescope (c : Lift x) : diff a b + diff b c = diff a c := by
  apply Subtype.ext
  funext g
  apply inj X
  simp only [AddSubgroup.coe_add,Pi.add_apply,map_add,diff_eq]
  abel

def residual (g : G) : X.TorsionCoeff 2 :=
  cut (f.f g - a.a.val g) (by rw [smul_sub,f.twice,a.twice,sub_self])

theorem residual_eq (g : G) : up X (residual a f g) = f.f g - a.a.val g := rfl

theorem residual_sub (g : G) :
    residual a f g - residual b f g = (diff a b).val g := by
  apply inj X
  rw [map_sub,residual_eq,residual_eq,diff_eq]
  abel

/-- The differential of any raised cochain is two-torsion. -/
def boundary (g h : G) : X.TorsionCoeff 2 :=
  cut (g • f.f h - f.f (g*h) + f.f g) (by
    rw [smul_add,smul_sub,smul_comm (2:ℕ),f.twice,f.twice,f.twice,
      (mem_Z1_iff.mp x.property).2,map_add,show up X (g • x.val h) = g • up X (x.val h) from rfl]
    abel)

end Delta
end
end CasselsRelations.Arith
