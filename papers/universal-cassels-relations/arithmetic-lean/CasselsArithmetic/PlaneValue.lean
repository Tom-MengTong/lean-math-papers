module

public import CasselsArithmetic.PlaneWeil
public import CasselsArithmetic.PlaneIndex

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
abbrev Errors (X : WeierstrassCurve ℚ) := ∀ i : Place, Coh (X⁄(Loc i)) 2

def cups (X : WeierstrassCurve ℚ) [X.IsElliptic] (τ : Places)
    (u : Errors X) (y : Coh X 2) (i : Place) : Br (Loc i) :=
  (X⁄(Loc i)).torsionWeilBrauerPairing 2 (two_unit (Loc i)) (u i) (X.torsionRes (τ i) 2 y)

/-- A formula in the marked plane on X. It records the whole family
of local Brauer classes. There is no choice of a degree-two map to E. -/
def Witness (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] (τ : Places)
    (x y : ScalarH ℚ) (C : MS.LocalBr) : Prop :=
  ∃ z w : Coh (Xcurve r D) 2,
    tests (markedTest r D) z = x ∧ tests (markedTest r D) w = y ∧
    ∃ u : Errors (Xcurve r D),
      (∀ i, readT (-2*coeffA r D) (coeffT r D) (Loc i) (u i) = 0) ∧
      (∀ i, (Xcurve r D).torsionRes (τ i) 2 z - u i ∈ (ordMap (Xcurve r D) (Loc i)).range) ∧
      cups (Xcurve r D) τ u w = C

variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}
  (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
  (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s) (τ : Places)

include h k hg a c b v w in
/-- The set of possible local profiles moves along the marked identification. -/
theorem transport {x y : ScalarH ℚ} {C : MS.LocalBr} (t : Witness r D τ x y C) :
    Witness s D τ x y C := by
  obtain ⟨z,m,hz,hm,u,l,e,rfl⟩ := t
  let F := explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology
  refine ⟨F z,F m,(common_test h k hg z).trans hz,(common_test h k hg m).trans hm,
    fun i => carry h k hg (τ i) (u i),fun i => (carry_first h k hg (τ i) _).trans (l i),?_,?_⟩
  · intro i
    have p := (all_compatible h k hg a c b v w τ i _).mpr (e i)
    rw [map_sub] at p
    unfold carry at p
    rw [restrict_natural] at p
    exact p
  · funext i
    unfold cups F
    rw [← restrict_natural]
    exact brauer _ (atMap_bij (τ i) _ (matchTwo_bijective h k hg)).injective _ _

end Plane
end
end CasselsRelations.Arith
