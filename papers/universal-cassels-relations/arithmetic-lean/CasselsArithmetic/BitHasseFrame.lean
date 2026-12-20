module

public import CasselsArithmetic.BitHasseTriangular

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "U" => KummerCoeff ℚ 2
local notation "H" => Z1 G U
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [DistribMulAction (AbsoluteGaloisGroup ℚ) V]
    {x : Z1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)}

/-- An extension of two constant binary lines. -/
structure Axes (V : Type) [AddCommGroup V] [DistribMulAction (AbsoluteGaloisGroup ℚ) V]
    (x : H) where
  a : V →+ F
  b : V →+ F
  onto : ∀ i j, ∃ v, a v = i ∧ b v = j
  one : ∀ v w, a v = a w → b v = b w → v = w
  move_a : ∀ g : G, ∀ v, a (g • v) = a v
  move_b : ∀ g : G, ∀ v, b (g • v) = b v + label x g * a v

variable (u : Axes V x)
omit [DiscreteTopology V] in
theorem coordinates (s : G → F) (t : G → F) (a : Continuous s) (b : Continuous t) :
    ∃ f : G → V, Continuous f ∧ (∀ g, u.a (f g) = s g) ∧ (∀ g, u.b (f g) = t g) := by
  choose h p q using fun i : F × F => u.onto i.1 i.2
  exact ⟨_, (continuous_of_discreteTopology (f:=h)).comp (a.prodMk b),
      fun g => p (s g,t g), fun g => q (s g,t g)⟩

def triangle (u : Axes V x) (z : Z2 G V) : Triangle x where
  a := fun p => u.a (z.val p)
  b := fun p => u.b (z.val p)
  first := by
    refine ⟨(continuous_of_discreteTopology (f:=u.a)).comp (mem_Z2_iff.mp z.property).1,?_⟩
    intro s t r
    rw [← map_add,(mem_Z2_iff.mp z.property).2,map_add,u.move_a]
  cont := (continuous_of_discreteTopology (f:=u.b)).comp (mem_Z2_iff.mp z.property).1
  second := by
    intro s t r
    rw [← map_add,(mem_Z2_iff.mp z.property).2,map_add,u.move_b]

theorem recover (z : Z2 G V) (i : Solution (triangle u z)) :
    ∃ f : G → V, Continuous f ∧ ∀ g h, g • f h - f (g*h) + f g = z.val (g,h) := by
  obtain ⟨s,a,p,t,b,q⟩ := i
  obtain ⟨f,e,y,v⟩ := coordinates u s t a b
  refine ⟨f,e,fun g h => u.one _ _ ?_ ?_⟩
  · rw [map_add,map_sub,u.move_a,y,y,y]
    exact p g h
  rw [map_add,map_sub,u.move_b,v,y,v,v]
  have l : t h - t (g*h) + t g = u.b (z.val (g,h)) - label x g * s h := q g h
  rw [show t h + label x g * s h - t (g*h) + t g =
    (t h - t (g*h) + t g) + label x g * s h by abel,l,sub_add_cancel]

end BitHasse
end
end CasselsRelations.Arith
