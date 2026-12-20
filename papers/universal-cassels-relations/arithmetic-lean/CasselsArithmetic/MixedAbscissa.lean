module

public import CasselsArithmetic.DeltaChoice

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {a b : ℚ} [(model a b).IsElliptic] {u v s t : K}

omit [CharZero K] [DecidableEq K] in
theorem slope_identity (u v s t : K) (p : t^2 + v^2 = 0) (e : s^2 + v^2 - u^2 = 0) :
    (v*(u*(u+v))-t*(s*(s+t)))^2 =
      (u*v+s*t+u*s)*(u*(u+v)-s*(s+t))^2 := by
  linear_combination
    (-s*(-2*u^2*s + 2*u^2*v + u*s^2 - u*s*v + 2*u*v^2 + s^3 - s^2*t + s*v^2 - s*t^2))*p +
    (u^3*s + u^3*v + 2*u^2*s*v + u^2*s*t + u^2*v^2 - u*s^3 - u*s^2*v - 2*u*s^2*t +
      2*u*s*v^2 - s^3*t + s^2*v^2)*e

omit [DecidableEq K] in
theorem separated (h : HalfData a b u v) (k : HalfData a b s t)
    (e : u^2 - v^2 = s^2) : u*(u+v) ≠ s*(s+t) := by
  have p : t^2 + v^2 = 0 := by linear_combination h.sm - k.sm - 2*e
  intro m
  have xe : (u*v*(u+v))^2 = (s*t*(s+t))^2 := by
    have f := h.smoothHalf.1
    have g := k.smoothHalf.1
    rw [equation_iff,m] at f
    rw [equation_iff] at g
    simp only [HalfData.c1, HalfData.c3,zero_mul,add_zero] at f g
    exact f.trans g.symm
  rw [show u*v*(u+v) = v*(u*(u+v)) by ring,show s*t*(s+t) = t*(s*(s+t)) by ring] at xe
  rw [m,mul_pow v,mul_pow t] at xe
  have b := mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero k.un k.plus)) xe
  apply pow_ne_zero 2 h.vn
  linear_combination (p+b)/2

theorem abscissa (h : HalfData a b u v) (k : HalfData a b s t)
    (e : u^2 - v^2 = s^2) :
    ∃ (y : K) (H : ((model a b)⁄K).toAffine.Nonsingular (u*s) y),
      h.liftPoint + k.liftPoint = .some _ _ H := by
  have ne := separated h k e
  have p : t^2 + v^2 = 0 := by linear_combination h.sm - k.sm - 2*e
  have sl : ((model a b)⁄K).toAffine.slope (u*(u+v)) (s*(s+t)) (u*v*(u+v)) (s*t*(s+t)) ^ 2 =
      u*v+s*t+u*s := by
    rw [Affine.slope,ite_eq_right ne,div_pow,div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr ne))]
    rw [← slope_identity _ _ _ _ p (by linear_combination -e)]
    ring
  have x : ((model a b)⁄K).toAffine.addX (u*(u+v)) (s*(s+t))
      (((model a b)⁄K).toAffine.slope (u*(u+v)) (s*(s+t)) (u*v*(u+v)) (s*t*(s+t))) = u*s := by
    rw [addX,HalfData.c1,HalfData.c2,sl]
    linear_combination e - h.sm
  rw [HalfData.liftPoint,HalfData.liftPoint,Point.add_of_X_ne ne]
  generalize_proofs m
  exact ⟨_,x ▸ m,by rw [Point.some.injEq]; exact ⟨x,rfl⟩⟩

end Mixed
end
end CasselsRelations.Arith
