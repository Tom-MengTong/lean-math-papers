module

public import CasselsArithmetic.TwistFinite

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {S : Finset ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D) (b : Aligned o L f B)
    (t : Update D B S)
    {x y : ℤ} (ux : UnitsAt S x) (uy : UnitsAt S y)

local notation "X" => Xcurve r D
local notation "Y" => Xcurve r B
theorem arch (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    Compatible h k hg ι := by
  intro z
  rw [real_image k,real_image h,fstRead,carry_first]

include h k hg c v a b t ux uy
set_option maxHeartbeats 1900000 in
theorem patch (τ : Places) (z w : Plane.Coh X 2) (u : Plane.Errors X)
    (zx : RepresentsInt r D z x) (wy : RepresentsInt r D w y)
    (l : ∀ i, fstRead r D (Loc i) (u i) = 0)
    (j : ∀ i, (X).torsionRes (τ i) 2 z - u i ∈ (ordMap X (Loc i)).range) :
    ∃ C', Plane.Witness r B τ (tests (markedTest r D) z) (tests (markedTest r D) w) C' ∧
      ∀ p : Nat.Primes, MS.finiteInv C' p - MS.finiteInv (Plane.cups X τ u w) p =
        ZMod.toRatAddCircle 2 (term S x y p) := by
  let F (p : ℕ) (hp : p.Prime) :=
    let _ : Fact p.Prime := ⟨hp⟩
    finite h k hg c v a b t ux uy (p := p) (τ (.finite p hp)) z w (u (.finite p hp))
      zx wy (l (.finite p hp)) (j (.finite p hp))
  let u' : Plane.Errors Y := fun i => match i with
    | .real => carry h k hg (K := Loc .real) (τ .real) (u .real)
    | .finite p hp => (F p hp).choose
  let G := explicitCoeff1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2) (matchTwo h k hg) continuous_of_discreteTopology
  refine ⟨Plane.cups Y τ u' (G w),⟨G z,G w,common_test h k hg _,common_test h k hg _,
    u',?_,?_,rfl⟩,?_⟩
  · intro i
    cases i with
    | real => exact (carry_first h k hg (K := Loc .real) (τ .real) _).trans (l .real)
    | finite p hp => exact (F p hp).choose_spec.1
  · intro i
    rw [← restrict_natural]
    cases i with
    | finite p hp => exact (F p hp).choose_spec.2.1
    | real =>
      have cmp : Compatible (K := Loc .real) h k hg (τ .real) := arch h k hg (τ .real)
      have q := (cmp _).mpr (j .real)
      rw [map_sub] at q
      exact q
  · rintro ⟨p,hp⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have eq := (F p hp).choose_spec.2.2
    unfold MS.finiteInv Plane.cups
    dsimp only
    rw [← restrict_natural]
    exact eq

end Twist
end
end CasselsRelations.Arith
