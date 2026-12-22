import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The Weierstrass model of Section 2. -/
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K]

def curve (d P M : K) : WeierstrassCurve K :=
  ⟨0, 2*d*(P-M), 0, -4*d^2*P*M, 0⟩

lemma cubic (d P M x : K) :
    x^3 + (curve d P M).a₂*x^2 + (curve d P M).a₄*x + (curve d P M).a₆ =
      x * (x+2*d*P) * (x-2*d*M) := by
  simp only [curve]; ring

instance normal (d P M : K) : (curve d P M).IsCharNeTwoNF := ⟨rfl,rfl⟩

lemma discriminant (d P M : K) : (curve d P M).Δ =
    2^10 * d^6 * P^2 * M^2 * (P+M)^2 := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma elliptic [CharZero K] {d P M : K} (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    (curve d P M).IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num : (2:K) ≠ 0)) (pow_ne_zero _ hd)) (pow_ne_zero _ hp))
    (pow_ne_zero _ hm)) (pow_ne_zero _ hs)

#print axioms cubic
#print axioms elliptic
end FourSelmer.Family
