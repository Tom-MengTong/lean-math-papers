module

public import CasselsArithmetic.TraceCriteria
public import CasselsArithmetic.ScaleGood
public import CasselsArithmetic.TwistCross

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [ppr : Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "G" => AbsoluteGaloisGroup R
local notation "U" => KummerCoeff R 2
local notation "C" => Z1 G U

open Signed
theorem good {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
    (p2 : ¬p ∣ 2) (p5 : ¬p ∣ 5)
    (pw : ¬p ∣ r.W.natAbs) (pn : ¬p ∣ r.N.natAbs) (pd : ¬p ∣ D) :
    ∃ _ : WeierstrassCurve.IsIntegral 𝒪[R] ((Xcurve r D)⁄R),
      (integralModel 𝒪[R] ((Xcurve r D)⁄R)).IsElliptic := by
  have zero : Cleared p (0:ℚ) := by simpa using clear_int (p := p) 0
  refine good_of_denominators (Xcurve r D) zero ?_ zero ?_ zero ?_
  · change Cleared p (-2*coeffA r D)
    simpa [coeffA,mul_assoc] using clear_int (p := p) (-2*r.a * (D:ℤ))
  · change Cleared p (coeffT r D)
    rw [show coeffT r D = ((5*(4*(r.N.natAbs:ℤ))^2*(D:ℤ)^2:ℤ):ℚ) by
      simp only [coeffT, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]]
    exact clear_int _
  let d : ℕ := 2^8 * (5*(2^2*r.N.natAbs)^2*D^2)^2 * (5*r.W.natAbs^4*D^2)
  have nd : ¬p ∣ d := by
    have pow {x i : ℕ} (n : ¬p ∣ x) : ¬ p ∣ x^i := fun e => n (ppr.out.dvd_of_dvd_pow e)
    have mul {x y : ℕ} (n : ¬p ∣ x) (m : ¬p ∣ y) : ¬p ∣ x*y :=
      fun e => (ppr.out.dvd_mul.mp e).elim n m
    exact mul (mul (pow p2) (pow (mul (mul p5 (pow (mul (pow p2) pn))) (pow pd))))
      (mul (mul p5 (pow pw)) (pow pd))
  have eq : (target r D).Δ = (d:ℚ) := by
    have w : (r.W.natAbs:ℚ)^4 = (r.W:ℚ)^4 := by
      have t := congrArg (fun i : ℤ => (i:ℚ))
        (show (r.W.natAbs:ℤ)^4 = r.W^4 by rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 4)])
      simpa only [Int.cast_pow,Int.cast_natCast] using t
    rw [target_delta];unfold d coeffB coeffT
    push_cast
    rw [w]
  change Cleared p (target r D).Δ⁻¹
  rw [eq]
  exact clear_inverse d nd

end ResiduePair
end
end CasselsRelations.Arith
