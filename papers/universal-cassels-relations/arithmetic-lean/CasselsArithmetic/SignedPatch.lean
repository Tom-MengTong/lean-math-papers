module

public import CasselsArithmetic.SignedFinite
public import CasselsArithmetic.SignedProfile

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {S : Finset ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D)
    (t : Twist.Update D B S)
    {x y : ℤ} (ux : Twist.UnitsAt S x) (uy : Twist.UnitsAt S y)

local notation "X" => E r D
local notation "Y" => E r B
include h k hg c v a t ux uy
set_option maxHeartbeats 1900000 in
theorem patch (τ : Places) (out : Outside h k hg S τ) (z w : Plane.Coh X 2) (u : Plane.Errors X)
    (zx : RepresentsInt r D z x) (wy : RepresentsInt r D w y)
    (l : ∀ i, read r D (Loc i) (u i) = 0)
    (real : Plane.cups X τ u w .real = 0)
    (j : ∀ i, (X).torsionRes (τ i) 2 z - u i ∈ (ordMap X (Loc i)).range) :
    ∃ C', Profile r B τ (tests (markedTest r D) z) (tests (markedTest r D) w) C' ∧
      ∀ p : Nat.Primes, MS.finiteInv C' p - MS.finiteInv (Plane.cups X τ u w) p =
        ZMod.toRatAddCircle 2 (Twist.term S x y p) := by
  let F (p : ℕ) (hp : p.Prime) :=
    let _ : Fact p.Prime := ⟨hp⟩
    finite h k hg c v a t ux uy (p := p) (τ (.finite p hp)) (out.2 p hp) z w (u (.finite p hp))
      zx wy (l (.finite p hp)) (j (.finite p hp))
  let u' : Plane.Errors Y := fun i => match i with
    | .real => carry h k hg (K := Loc .real) (τ .real) (u .real)
    | .finite p hp => (F p hp).choose
  let G := explicitCoeff1 (AbsoluteGaloisGroup ℚ) ((E r D).TorsionCoeff 2) (matchTwo h k hg) continuous_of_discreteTopology
  refine ⟨Plane.cups Y τ u' (G w),⟨G z,G w,common_test h k hg _,common_test h k hg _,
    u',?_,?_,rfl,?_⟩,?_⟩
  · intro i
    cases i with
    | real => exact (carry_first h k hg (K := Loc .real) (τ .real) _).trans (l .real)
    | finite p hp => exact (F p hp).choose_spec.1
  · intro i
    rw [← restrict_natural]
    cases i with
    | finite p hp => exact (F p hp).choose_spec.2.1
    | real =>
      have q := out.1 _ (j .real)
      rw [map_sub] at q
      exact q
  · unfold Plane.cups
    dsimp only [u',G]
    rw [← restrict_natural]
    unfold carry
    rw [Plane.brauer _ (atMap_bij (K := Loc .real) (τ .real) _ (matchTwo_bijective h k hg)).injective]
    exact real
  · rintro ⟨p,hp⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have eq := (F p hp).choose_spec.2.2
    unfold MS.finiteInv Plane.cups
    dsimp only
    rw [← restrict_natural]
    exact eq


end Signed
end
end CasselsRelations.Arith
