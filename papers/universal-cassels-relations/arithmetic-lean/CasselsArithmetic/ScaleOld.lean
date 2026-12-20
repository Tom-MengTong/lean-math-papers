module

public import CasselsArithmetic.ScaleSquare

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {I : Type} [Fintype I] {o : Old I} {S : Finset ℕ}
    (t : Twist.Update D B S) (fixed : FixedPlaces (o.M*D) (∏ p ∈ S, p))
include t fixed

theorem at_real (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    Preserves h k hg τ :=
  at_square h k hg τ t.mul t.pos fixed.real

theorem at_old {p : ℕ} [Fact p.Prime] (old : p ∣ o.M*D)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]) : Preserves h k hg τ :=
  at_square h k hg τ t.mul t.pos (fixed.finite p old)

theorem at_two (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[2]) :
    Preserves h k hg τ :=
  at_old h k hg t fixed (dvd_trans (by decide : 2 ∣ 40)
    (dvd_trans o.dvd (dvd_mul_right _ _))) τ

end Signed
end
end CasselsRelations.Arith
