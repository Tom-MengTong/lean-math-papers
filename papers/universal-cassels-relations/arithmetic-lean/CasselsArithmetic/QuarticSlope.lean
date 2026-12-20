module

public import CasselsArithmetic.QuarticWeight

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

omit [CharZero F] [DecidableEq F] in
theorem norm {x y d c : F} (h : y^2 = x*(x-d)^2+c^2*x^2) :
    plus d c x y * plus d c x (-y) = (x-d)^4 := by
  unfold plus
  linear_combination -4*c^2*h

omit [CharZero F] [DecidableEq F] in
theorem translate {x y d c m x' y' : F}
    (h : y^2 = x*(x-d)^2+c^2*x^2) (ne : x ≠ d)
    (l : m*(x-d) = y-d*c) (e : x' = m^2-c^2+d-x)
    (g : y' = -d*c-m*(x'-d)) :
    plus d c x y * x' = d*(x-d)^2 ∧
    plus d c x y * y' = d*c*(x^2-d^2) ∧
    plus d c x y * x'^2 = d^2 * plus d c x (-y) := by
  have n := sub_ne_zero.mpr ne
  have z : (y-c*x)*(y+c*x) = x*(x-d)^2 := by linear_combination h
  have t : (m-c)*(y+c*x) = x*(x-d) := by
    apply mul_right_cancel₀ n
    linear_combination (y+c*x)*l + z
  have k : (x'-d)*(x-d) = -2*d*c*(m-c) := by
    linear_combination (x-d)*e + (m-c)*l + t
  have r : plus d c x y * (m-c) = (x-d)*(y+c*x) := by
    unfold plus
    linear_combination (x-d)*l + 2*c*t
  have b : plus d c x y*(x'-d) = -2*d*c*(y+c*x) := by
    apply mul_right_cancel₀ n
    linear_combination (plus d c x y)*k - 2*d*c*r
  have j : plus d c x y * x' = d*(x-d)^2 := by
    unfold plus at b ⊢
    linear_combination b
  refine ⟨j,?_,?_⟩
  · unfold plus at b ⊢
    linear_combination ((x-d)^2 + 2*c*(y+c*x))*g - m*b + 2*d*c*t
  · have nz := (mul_ne_zero_iff.mp (show plus d c x y * plus d c x (-y) ≠ 0 by
      rw [norm h]; exact pow_ne_zero _ n)).1
    apply mul_left_cancel₀ nz
    linear_combination (plus d c x y*x' + d*(x-d)^2)*j - d^2*(norm h)

end Quartic
end
end CasselsRelations.Arith
