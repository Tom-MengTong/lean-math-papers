import FamilyModel
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination

/-! A point of the two-cover over the quadratic extension. Translating
by the distinguished point of order two changes exactly two signs.
Neither division by a root coordinate nor odd residue characteristic
occurs here. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace FourSelmer.Bridge
variable {K : Type*} [Field K]

structure Roots (W : WeierstrassCurve K) (e i j : K) : Prop where
  a1 : W.a₁ = 0
  a3 : W.a₃ = 0
  a2 : W.a₂ = -(e+i+j)
  cubic : ∀ x, x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ = (x-e)*(x-i)*(x-j)
  ie : i ≠ e
  je : j ≠ e
  ji : j ≠ i

def cx (e r c d : K) : K := e + (r+c)*(r+d)
def cy (r c d : K) : K := (c+d)*(r+c)*(r+d)

variable {W : WeierstrassCurve K} {e i j r c d : K}

theorem cx_i (h : r^2-c^2 = i-e) : cx e r c d - i = (r+c)*(c+d) := by
  unfold cx
  linear_combination h

theorem cx_j (h : r^2-d^2 = j-e) : cx e r c d - j = (r+d)*(c+d) := by
  unfold cx
  linear_combination h

theorem cx_ne (E : Roots W e i j) (h : r^2-c^2 = i-e) (k : r^2-d^2 = j-e) :
    cx e r c d ≠ e ∧ cx e r c d ≠ i ∧ cx e r c d ≠ j := by
  have a : r+c ≠ 0 := fun m => E.ie (by linear_combination (r-c)*m - h)
  have b : r+d ≠ 0 := fun m => E.je (by linear_combination (r-d)*m - k)
  have t : c+d ≠ 0 := fun m => E.ji (by linear_combination (c-d)*m + h - k)
  refine ⟨sub_ne_zero.mp ?_,sub_ne_zero.mp ?_,sub_ne_zero.mp ?_⟩
  · rw [cx,add_sub_cancel_left];exact mul_ne_zero a b
  · rw [cx_i h];exact mul_ne_zero a t
  rw [cx_j k];exact mul_ne_zero b t

variable [W.IsElliptic]
theorem Roots.base (E : Roots W e i j) : W.toAffine.Nonsingular e 0 := by
  rw [←W.toAffine.equation_iff_nonsingular,W.toAffine.equation_iff,E.cubic]
  ring

theorem Roots.nonsing (E : Roots W e i j) (h : r^2-c^2 = i-e) (k : r^2-d^2 = j-e) :
    W.toAffine.Nonsingular (cx e r c d) (cy r c d) := by
  rw [←W.toAffine.equation_iff_nonsingular,W.toAffine.equation_iff,E.cubic,E.a1,E.a3,cx_i h,cx_j k]
  unfold cy cx
  ring

variable [DecidableEq K]
theorem Roots.translate (E : Roots W e i j) (h : r^2-c^2 = i-e) (k : r^2-d^2 = j-e) :
    Point.some _ _ (E.nonsing h k) + Point.some _ _ E.base =
      Point.some _ _ (E.nonsing (c:=-c) (d:=-d) (by simpa using h) (by simpa using k)) := by
  have n := (cx_ne E h k).1
  have m : W.toAffine.slope (cx e r c d) e (cy r c d) 0 = c+d := by
    rw [slope_of_X_ne n,div_eq_iff (sub_ne_zero.mpr n)]
    unfold cx cy
    ring
  have a : W.toAffine.addX (cx e r c d) e (c+d) = cx e r (-c) (-d) := by
    rw [addX,E.a1,E.a2]
    unfold cx
    linear_combination -h - k
  rw [Point.add_of_X_ne n,Point.some.injEq]
  constructor
  · rw [m,a]
  rw [m,addY,negAddY,negY,E.a1,E.a3,a]
  unfold cx cy
  ring

#print axioms Roots.translate
end FourSelmer.Bridge
