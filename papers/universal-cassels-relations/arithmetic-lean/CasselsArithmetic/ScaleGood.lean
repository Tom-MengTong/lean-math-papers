module

public import CasselsArithmetic.ScaleDenom
public import CasselsArithmetic.SignedTransfer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

open ValuativeRel
variable {p : ℕ} [Fact p.Prime]

theorem good_outside {r : Row} {D : ℕ} [(E r D).IsElliptic]
    (p2 : ¬p ∣ 2) (p5 : ¬p ∣ 5)
    (pw : ¬p ∣ r.W.natAbs) (pn : ¬p ∣ r.N.natAbs) (pd : ¬p ∣ D) :
    ∃ _ : WeierstrassCurve.IsIntegral 𝒪[ℚ_[p]] ((E r D)⁄ℚ_[p]),
      (integralModel 𝒪[ℚ_[p]] ((E r D)⁄ℚ_[p])).IsElliptic := by
  have zero : Cleared p (0:ℚ) := by simpa using clear_int (p := p) 0
  refine good_of_denominators (E r D) zero ?_ zero ?_ zero ?_
  · change Cleared p (coeffA r D)
    simpa [coeffA] using clear_int (p := p) (r.a * (D:ℤ))
  · change Cleared p (coeffB r D)
    rw [show coeffB r D = ((5*r.W^4*(D:ℤ)^2:ℤ):ℚ) by unfold coeffB;push_cast;rfl]
    exact clear_int _
  let d := 2^4 * (5*r.W.natAbs^4*D^2)^2 * (5*(2^2*r.N.natAbs)^2*D^2)
  have pr := (Fact.out : p.Prime)
  have nd : ¬p ∣ d := by
    have pow {x i : ℕ} (n : ¬p ∣ x) : ¬ p ∣ x^i := fun e => n (pr.dvd_of_dvd_pow e)
    have mul {x y : ℕ} (n : ¬p ∣ x) (m : ¬p ∣ y) : ¬p ∣ x*y :=
      fun e => (pr.dvd_mul.mp e).elim n m
    exact mul (mul (pow p2) (pow (mul (mul p5 (pow pw)) (pow pd))))
      (mul (mul p5 (pow (mul (pow p2) pn))) (pow pd))
  have eq : (source r D).Δ = (d:ℚ) := by
    have w : (r.W.natAbs:ℚ)^4 = (r.W:ℚ)^4 := by
      have t := congrArg (fun i : ℤ => (i:ℚ)) (show (r.W.natAbs:ℤ)^4 = r.W^4 by
        rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 4)])
      simpa only [Int.cast_pow,Int.cast_natCast] using t
    rw [source_delta];unfold d coeffB coeffT
    push_cast
    rw [w]
  change Cleared p (source r D).Δ⁻¹
  rw [eq]
  exact clear_inverse d nd

end Signed
end
end CasselsRelations.Arith
