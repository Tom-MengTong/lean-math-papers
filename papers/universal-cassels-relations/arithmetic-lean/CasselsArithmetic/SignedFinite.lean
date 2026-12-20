module

public import CasselsArithmetic.SignedFresh

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

def RepresentsInt (r : Row) (D : ℕ) [(E r D).IsElliptic]
    (z : Plane.Coh (E r D) 2) (x : ℤ) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = x ∧ tests (markedTest r D) z = value u
variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {S : Finset ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D)
    (t : Twist.Update D B S)
    {x y : ℤ} (ux : Twist.UnitsAt S x) (uy : Twist.UnitsAt S y)
/-- One-way transport suffices away from the new primes. -/
def Preserves (h : Good r D) (k : Good r B) (hg : g^2 = 5)
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) : Prop :=
  ∀ z, z ∈ (ordMap (E r D) K).range → carry h k hg ι z ∈ (ordMap (E r B) K).range

def Outside (h : Good r D) (k : Good r B) (hg : g^2 = 5) (S : Finset ℕ) (τ : Places) : Prop :=
  Preserves (K := Loc .real) h k hg (τ .real) ∧
  ∀ p (hp : p.Prime), p ∉ S → Preserves (K := Loc (.finite p hp)) h k hg (τ (.finite p hp))

theorem common_test (x : Plane.Coh (E r D) 2) :
    tests (markedTest r B) (explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology x) =
      tests (markedTest r D) x :=
  carry_test _ _ _ _ _ (matchTwo_bijective h k hg).injective (match_T h k hg) x

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "X" => E r D
local notation "Y" => E r B
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
local notation "C" => carry h k hg τ
local notation "P" => torsionWeilBrauerPairing (X⁄R) 2 (two_unit R)
local notation "Q" => torsionWeilBrauerPairing (Y⁄R) 2 (two_unit R)

include c v a t ux uy in
set_option maxHeartbeats 1400000 in
theorem finite (cmp : p ∉ S → Preserves h k hg τ) (z w : Plane.Coh X 2) (u : Plane.Coh (X⁄R) 2)
    (zx : RepresentsInt r D z x) (wy : RepresentsInt r D w y)
    (l : read r D R u = 0) (j : (X).torsionRes τ 2 z - u ∈ (ordMap X R).range) :
    ∃ u' : Plane.Coh (Y⁄R) 2, read r B R u' = 0 ∧
      C ((X).torsionRes τ 2 z) - u' ∈ (ordMap Y R).range ∧
      invMap R (Q u' (C ((X).torsionRes τ 2 w))) - invMap R (P u ((X).torsionRes τ 2 w)) =
        ZMod.toRatAddCircle 2 (Twist.term S x y ⟨p,Fact.out⟩) := by
  by_cases hp : p ∈ S
  · obtain ⟨_,odd,ns⟩ := t.fresh p hp
    have d : p ∣ ∏ l ∈ S, l := Finset.dvd_prod_of_mem id hp
    simp only [Twist.term,hp,↓reduceIte]
    exact repair h k hg τ c v a t.mul odd ns d t.sf _ _ _ l j _ _
      (local_bit odd τ z (ux p hp) zx) (local_bit odd τ w (uy p hp) wy)
  refine ⟨C u,(carry_first h k hg τ u).trans l,?_,?_⟩
  · rw [← map_sub];exact cmp hp _ j
  rw [cup_carry,sub_self]
  simp [Twist.term,hp]

end Signed
end
end CasselsRelations.Arith
