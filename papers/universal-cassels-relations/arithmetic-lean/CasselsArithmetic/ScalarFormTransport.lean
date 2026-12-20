module

public import CasselsArithmetic.PlaneNaturality
public import CasselsArithmetic.EveryPlaceImage
public import CasselsArithmetic.FlexibleIndex

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame
open Isogeny.Hom (ofIsogeny)
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => Xcurve r D
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
variable {τ : Places} {n : ℕ}
variable (b : Vec n →ₗ[F] (J → F))

open Plane
variable {r' : Row} (k : Good r' D) (c' : Certified r' o.d) (v' : covered o r')

include h k a c c' v v' in
/-- The Brauer profile in the two-torsion plane is independent of the
curve, with no constraints on how the split divisors are ordered. -/
theorem transport [(X).IsElliptic] [(Xcurve r' D).IsElliptic] {x y : ScalarH ℚ}
    {C : MS.LocalBr} (t : Witness r D τ x y C) : Witness r' D τ x y C := by
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  obtain ⟨z,m,hz,hm,u,l,e,rfl⟩ := t
  let f := explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology
  refine ⟨f z,f m,(common_test h k hg z).trans hz,(common_test h k hg m).trans hm,
    fun i => carry h k hg (τ i) (u i),fun i => (carry_first h k hg (τ i) _).trans (l i),?_,?_⟩
  · intro i
    have p := (EveryPlace.compatible h k hg a c c' v v' τ i _).mpr (e i)
    rw [map_sub] at p
    unfold carry at p
    rw [restrict_natural] at p
    exact p
  · funext i
    unfold cups f
    rw [← restrict_natural]
    exact brauer _ (atMap_bij (τ i) _ (matchTwo_bijective h k hg)).injective _ _

end ScalarForm
end
end CasselsRelations.Arith
