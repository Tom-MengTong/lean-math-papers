module

public import CasselsArithmetic.SignedRead
public import CasselsArithmetic.SignedRepair
public import CasselsArithmetic.SignedSource

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "X" => E r D
local notation "Y" => E r B
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
local notation "C" => carry h k hg τ
local notation "P" => torsionWeilBrauerPairing (X⁄R) 2 (two_unit R)
local notation "Q" => torsionWeilBrauerPairing (Y⁄R) 2 (two_unit R)



/-- At each new prime the local change is the product of the two
Legendre bits of the signed integral representatives. -/
theorem fresh {I : Type} [Fintype I] {o : Old I} {n : ℕ} {L : Tail n I}
    {f : Site n I → ℕ} (c : Certified r o.d) (v : covered o r) (s : Aligned o L f D)
    {S : Finset ℕ} (t : Twist.Update D B S) (hp : p ∈ S)
    (x y : Vec n) (z w : Plane.Coh X 2) (u : Plane.Coh (X⁄R) 2)
    (zx : ∃ a : ℚˣ, (a:ℚ) = sourceRep f L x ∧ tests (markedTest r D) z = value a)
    (wy : ∃ a : ℚˣ, (a:ℚ) = sourceRep f L y ∧ tests (markedTest r D) w = value a)
    (zero : read r D R u = 0) (j : (X).torsionRes τ 2 z-u ∈ (ordMap X R).range) :
    ∃ u' : Plane.Coh (Y⁄R) 2, read r B R u' = 0 ∧
      C ((X).torsionRes τ 2 z) - u' ∈ (ordMap Y R).range ∧
      invMap R (Q u' (C ((X).torsionRes τ 2 w))) - invMap R (P u ((X).torsionRes τ 2 w)) =
        ZMod.toRatAddCircle 2 (reading p (sourceRep f L x) * reading p (sourceRep f L y)) := by
  obtain ⟨_,odd,ns⟩ := t.fresh p hp
  have d : p ∣ ∏ l ∈ S, l := Finset.dvd_prod_of_mem id hp
  exact repair h k hg τ c v s t.mul odd ns d t.sf ((X).torsionRes τ 2 z) ((X).torsionRes τ 2 w) u zero j _ _
    (local_bit odd τ z (units s t x p hp) zx) (local_bit odd τ w (units s t y p hp) wy)

end Signed
end
end CasselsRelations.Arith
