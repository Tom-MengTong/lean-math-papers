module

public import CasselsArithmetic.Roots

@[expose] public section
/-! A nonzero root gives an actual point of order two over any
characteristic-zero extension, including each split completion. -/
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [CharZero K] {a b : ℚ} [(model a b).IsElliptic]

scoped instance over_smooth : ((model a b)⁄K).IsElliptic :=
  inferInstanceAs (((model a b).map (algebraMap ℚ K)).IsElliptic)

theorem marked_smooth : ((model a b)⁄K).toAffine.Nonsingular 0 0 := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  simp [model]

omit [(model a b).IsElliptic] in
theorem marked_y : ((model a b)⁄K).toAffine.polynomialY.evalEval 0 0 = 0 := by
  rw [evalEval_polynomialY_zero]
  exact map_zero (algebraMap ℚ K)

theorem root_smooth {x : K} (hx : x^2 + (a:K)*x + (b:K) = 0) : ((model a b)⁄K).toAffine.Nonsingular x 0 := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  change (0:K)^2 + _ * x * 0 + _ * 0 = x^3 + algebraMap ℚ K a * x^2 +
    algebraMap ℚ K b * x + algebraMap ℚ K 0
  rw [map_zero]
  change 0^2 + _ * x * 0 + _ * 0 = x^3 + (a:K) * x^2 + (b:K)*x + 0
  linear_combination -x * hx

def pointAt {x : K} (hx : x^2 + (a:K)*x + (b:K) = 0) : ((model a b)⁄K).toAffine.Point :=
  .some x 0 (root_smooth hx)

theorem pointAt_ne {x : K} (hx : x^2 + (a:K)*x + (b:K) = 0) : pointAt hx ≠ 0 :=
  Point.some_ne_zero _

theorem pointAt_twice [DecidableEq K] {x : K} (hx : x^2 + (a:K)*x + (b:K) = 0) :
    pointAt hx + pointAt hx = 0 := by
  apply Point.add_self_of_Y_eq
  simp [negY,model]

end
end CasselsRelations.Arith
