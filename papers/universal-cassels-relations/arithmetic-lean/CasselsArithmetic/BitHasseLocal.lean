module

public import CasselsArithmetic.BitHasseFrame
public import CasselsArithmetic.BitHasseSolve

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

variable (u : Axes V x) (z : Z2 (AbsoluteGaloisGroup ℚ) V) (τ : Places)
def At (τ : Places) (z : Z2 (AbsoluteGaloisGroup ℚ) V) (v : Place) :=
  ∃ f : AbsoluteGaloisGroup (Loc v) → V, Continuous f ∧
    ∀ g h, absoluteGaloisGroupMap (τ v) g • f h - f (g*h) + f g =
      z.val (absoluteGaloisGroupMap (τ v) g,absoluteGaloisGroupMap (τ v) h)

theorem at_first (v : Place) (s : At τ z v) :
    Exact (res (τ v) (triangle u z).a) := by
  obtain ⟨f,c,e⟩ := s
  refine ⟨_,(continuous_of_discreteTopology (f:=u.a)).comp c,fun g h => ?_⟩
  have t := congrArg u.a (e g h)
  rw [map_add,map_sub,u.move_a] at t
  exact t

theorem at_second (v : Place) (s : At τ z v) (r : SplitAt τ x v) :
    Exact (res (τ v) (triangle u z).b) := by
  obtain ⟨f,c,e⟩ := s
  refine ⟨_,(continuous_of_discreteTopology (f:=u.b)).comp c,fun g h => ?_⟩
  have t := congrArg u.b (e g h)
  rw [map_add,map_sub,u.move_b,r g,zero_mul,add_zero] at t
  exact t

include u in
theorem exact_plane (s : Supplies τ x) (h : ∀ v, At τ z v) :
    ∃ f : G → V, Continuous f ∧ ∀ g h, g • f h - f (g*h) + f g = z.val (g,h) :=
  recover u z (solve τ _ s (fun v => at_first u z τ v (h v))
    (fun v => at_second u z τ v (h v)))

end BitHasse
end
end CasselsRelations.Arith
