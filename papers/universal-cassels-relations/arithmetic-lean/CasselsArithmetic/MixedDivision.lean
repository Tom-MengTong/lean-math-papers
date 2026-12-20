module

public import CasselsArithmetic.MixedRoot

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes
variable {a b : ℚ}
local notation "X" => (model a b)
local notation "G" => AbsoluteGaloisGroup ℚ

/-- Signed differences of halves. The sign is chosen on the double. -/
def signed {A : Type} [AddCommGroup A] (d : F) (x : A) : A :=
  if d = 0 then x else -x

def lineChip {A : Type} [AddCommGroup A] (T x : A) : F :=
  if x = 0 ∨ x = T then 0 else 1

theorem line_sign {A : Type} [AddCommGroup A] (T x : A) :
    sign (lineChip T x) = if x = 0 ∨ x = T then (1 : Closure) else -1 := by
  unfold lineChip
  split <;> simp

theorem signed_add {A : Type} [AddCommGroup A] (d : F) (x y : A) :
    signed d (x+y) = signed d x + signed d y := by
  unfold signed
  split <;> simp [add_comm]

def division (e : Closure) (P : ((model a b)⁄Closure).toAffine.Point) : Closure :=
  ((P.xCoord-e)^2 + ((model a b)⁄Closure).toAffine.polynomialX.evalEval e 0) /
    ((model a b)⁄Closure).toAffine.polynomialY.evalEval P.xCoord P.yCoord

theorem division_signed (d : F) (e : Closure) (P : ((model a b)⁄Closure).toAffine.Point) (n : P ≠ 0) :
    division e (signed d P) = sign d * division e P := by
  rcases binary d with rfl|rfl
  · simp [signed]
  simp only [signed,one_ne_zero,ite_false,sign_one,division,Point.xCoord_neg,Point.yCoord_neg n]
  simp [negY,evalEval_polynomialY,div_neg_eq_neg_div]

theorem division_map {e : Closure} (σ : G) (v : σ e = e) (P : ((model a b)⁄Closure).toAffine.Point) :
    σ (division e P) = division e (Point.map σ.toAlgHom P) := by
  simp [division,evalEval_polynomialY,evalEval_polynomialX,map_ofNat,v]

set_option maxHeartbeats 800000 in
theorem signed_read {e : Closure} (T : ((model a b)⁄Closure).toAffine.Nonsingular e 0)
    (σ : G) (v : σ e = e) (P R : ((model a b)⁄Closure).toAffine.Point)
    (n : P+P ≠ 0) (w : R+R = 0) (d : F)
    (t : Point.map σ.toAlgHom P = signed d P + R) :
    Reads σ ((P+P).xCoord-e) (d + lineChip (.some _ _ T) R) := by
  have z : P ≠ 0 := by intro i;apply n;rw [i,zero_add]
  have f : ((model a b)⁄Closure).toAffine.polynomialY.evalEval e 0 = 0 := by
    simp [evalEval_polynomialY]
  refine ⟨division e P,?_,?_⟩
  · cases P with
    | zero => exact (z rfl).elim
    | some x y h =>
      have j := mt (Point.some_add_self_eq_zero_iff h).mpr n
      simp only [division,Point.xCoord_some,Point.yCoord_some,div_pow]
      exact (div_eq_iff (pow_ne_zero 2 j)).mpr
        (Point.xCoord_add_self_sub_mul_sq T.1 f h j).symm
  · rw [division_map σ v,t,sign_add,line_sign]
    have h : division e (signed d P + R) =
        (if R = 0 ∨ R = .some _ _ T then 1 else -1) * division e (signed d P) := by
      have g : signed d P + signed d P ≠ 0 := by
        rw [← signed_add,signed]
        split
        · exact n
        exact neg_ne_zero.mpr n
      generalize signed d P = J at g ⊢
      cases J with
      | zero => exact (g (zero_add _)).elim
      | some x y p =>
        simp only [division,Point.xCoord_some,Point.yCoord_some]
        exact Point.sq_xCoord_add_sub_add_evalEval_polynomialX_div T f p
          (mt (Point.some_add_self_eq_zero_iff p).mpr g) w
    rw [h,division_signed _ _ _ z]
    rw [← mul_assoc,mul_comm _ (sign d)]
    by_cases u : R = 0 ∨ R = .some _ _ T
    · simp only [ite_eq_left u]
    simp only [ite_eq_right u]

end Mixed
end
end CasselsRelations.Arith
