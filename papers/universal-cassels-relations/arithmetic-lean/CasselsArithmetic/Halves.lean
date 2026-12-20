module

public import CasselsArithmetic.LocalPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

/-- The nonzero roots of the quadratic factor are u² and u²-v². -/
structure HalfData {K : Type} [Field K] [CharZero K] (a b : ℚ) (u v : K) : Prop where
  sm : (a:K) = v^2-2*u^2
  pr : (b:K) = u^2*(u^2-v^2)
  un : u ≠ 0
  vn : v ≠ 0
  dn : u^2-v^2 ≠ 0

namespace HalfData
variable {K : Type} [Field K] [CharZero K] {a b : ℚ} {u v : K}
variable (h : HalfData a b u v)
theorem c1 : ((model a b)⁄K).toAffine.a₁ = 0 := map_zero (algebraMap ℚ K)
theorem c2 : ((model a b)⁄K).toAffine.a₂ = (a:K) := rfl
theorem c3 : ((model a b)⁄K).toAffine.a₃ = 0 := map_zero (algebraMap ℚ K)
theorem c4 : ((model a b)⁄K).toAffine.a₄ = (b:K) := rfl
theorem c6 : ((model a b)⁄K).toAffine.a₆ = 0 := map_zero (algebraMap ℚ K)
include h

theorem both : HalfData a b (-u) (-v) :=
  ⟨by rw [neg_sq,neg_sq,h.sm],by rw [neg_sq,neg_sq,h.pr],neg_ne_zero.mpr h.un,
   neg_ne_zero.mpr h.vn,by rw [neg_sq,neg_sq];exact h.dn⟩

theorem flip : HalfData a b u (-v) :=
  ⟨by rw [neg_sq,h.sm],by rw [neg_sq,h.pr],h.un,neg_ne_zero.mpr h.vn,by rw [neg_sq];exact h.dn⟩

theorem plus : u + v ≠ 0 :=
  left_ne_zero_of_mul (show (u+v)*(u-v) ≠ 0 by rw [← sq_sub_sq];exact h.dn)

theorem root : (u^2)^2+(a:K)*u^2+(b:K) = 0 := by rw [h.sm,h.pr];ring

variable [(model a b).IsElliptic]
theorem smoothHalf : ((model a b)⁄K).toAffine.Nonsingular (u*(u+v)) (u*v*(u+v)) := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  rw [c1,c2,c3,c4,c6,h.sm,h.pr]
  ring

def liftPoint (h : HalfData a b u v) : ((model a b)⁄K).toAffine.Point :=
  .some _ _ h.smoothHalf

variable [DecidableEq K]
omit [DecidableEq K] in
theorem neg_lift : h.both.liftPoint = -h.liftPoint := by
  rw [liftPoint,liftPoint,Point.neg_some,Point.some.injEq]
  simp only [negY,c1,c3]
  constructor <;> ring

theorem flip_lift : h.flip.liftPoint = h.liftPoint + .some 0 0 marked_smooth := by
  have ne := mul_ne_zero h.un h.plus
  have sl : ((model a b)⁄K).toAffine.slope (u*(u+v)) 0 (u*v*(u+v)) 0 = v := by
    rw [Affine.slope,ite_eq_right ne]
    simp only [sub_zero]
    exact (div_eq_iff ne).mpr (by ring)
  rw [liftPoint,liftPoint,Point.add_of_X_ne ne,Point.some.injEq,sl]
  simp only [addY,negY,negAddY,addX,c1,c2,c3,h.sm]
  constructor <;> ring

theorem twice_lift : h.liftPoint + h.liftPoint = pointAt h.root := by
  have ny : u*v*(u+v) ≠ ((model a b)⁄K).toAffine.negY (u*(u+v)) (u*v*(u+v)) := by
    simp only [negY,c1,c3,zero_mul,sub_zero]
    intro eq
    apply mul_ne_zero (by norm_num : (2:K) ≠ 0) (mul_ne_zero (mul_ne_zero h.un h.vn) h.plus)
    linear_combination eq
  have sl : ((model a b)⁄K).toAffine.slope (u*(u+v)) (u*(u+v)) (u*v*(u+v)) (u*v*(u+v)) = u+v := by
    rw [Affine.slope,ite_eq_left rfl,ite_eq_right ny,div_eq_iff (sub_ne_zero.mpr ny)]
    simp only [negY,c1,c2,c3,c4,h.sm,h.pr]
    ring
  rw [liftPoint,pointAt,Point.add_self_of_Y_ne ny,Point.some.injEq,sl]
  simp only [addY,negY,negAddY,addX,c1,c2,c3,h.sm]
  constructor <;> ring

end HalfData

end
end CasselsRelations.Arith
