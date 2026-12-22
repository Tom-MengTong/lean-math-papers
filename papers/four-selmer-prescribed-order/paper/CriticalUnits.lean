import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Unit translations and the two critical residue classes. -/

namespace FourSelmer

section Algebra
variable {R : Type*} [CommRing R]

private theorem checkInverse {d : R} (hd : d^3 = 0) (t : R) (x : Rˣ) :
    ((x : R) + d*t) * ((↑x⁻¹ : R) - d*t*(↑x⁻¹ : R)^2 +
       (d*t)^2*(↑x⁻¹ : R)^3) = 1 := by
  linear_combination (1 - d*t*(↑x⁻¹ : R) + (d*t)^2*(↑x⁻¹ : R)^2) * x.mul_inv +
    (t^3 * (↑x⁻¹ : R)^3) * hd

/-- The inverse expansion terminates after degree two. -/
def translated {d : R} (hd : d^3 = 0) (t : R) (x : Rˣ) : Rˣ where
  val := (x : R) + d*t
  inv := (↑x⁻¹ : R) - d*t*(↑x⁻¹ : R)^2 + (d*t)^2*(↑x⁻¹ : R)^3
  val_inv := checkInverse hd t x
  inv_val := (mul_comm _ _).trans (checkInverse hd t x)

noncomputable def translation {d : R} (hd : d^3 = 0) (t : R) : Equiv.Perm Rˣ where
  toFun := translated hd t
  invFun := translated hd (-t)
  left_inv x := by
    apply Units.ext
    change (x : R) + d*t + d*(-t) = ↑x
    ring
  right_inv x := by
    apply Units.ext
    change (x : R) + d*(-t) + d*t = ↑x
    ring

def phase (u v : R) (x : Rˣ) : R := u * (x : R) + v * (↑x⁻¹ : R)
def deriv (u v : R) (x : Rˣ) : R := u - v * (↑x⁻¹ : R)^2
def quad (v : R) (x : Rˣ) : R := v * (↑x⁻¹ : R)^3

theorem phase_translation {d : R} (hd : d^3 = 0) (t u v : R) (x : Rˣ) :
    phase u v (translation hd t x) =
      phase u v x + d * deriv u v x * t + d^2 * quad v x * t^2 := by
  change u * ((x : R) + d*t) + v * ((↑x⁻¹ : R) - d*t*(↑x⁻¹ : R)^2 +
    (d*t)^2*(↑x⁻¹ : R)^3) = _
  unfold phase deriv quad
  ring

/-- Criticality can be tested without inverses. -/
theorem clear_deriv (e u v : R) (x : Rˣ) :
    e * deriv u v x = 0 ↔ e * (u * (x : R)^2 - v) = 0 := by
  have h : e * (u * (x : R)^2 - v) = (x : R)^2 * (e * deriv u v x) := by
    unfold deriv
    linear_combination (e*v*((x : R)*(↑x⁻¹ : R)+1))*x.mul_inv
  rw [h]
  constructor
  · intro h0
    rw [h0, mul_zero]
  · intro h0
    exact (x.isUnit.pow 2).mul_left_cancel (h0.trans (mul_zero _).symm)

variable [IsLocalRing R]

theorem critical_unit {u v e : R} (hu : IsUnit u) (he : e ≠ 0)
    (x : Rˣ) (hx : e * (u * (x : R)^2 - v) = 0) : IsUnit v := by
  have h : IsUnit (u * (x : R)^2 - v + v) := by
    rw [sub_add_cancel]
    exact hu.mul (x.isUnit.pow 2)
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h' | h'
  · exact False.elim (he (h'.mul_right_cancel (hx.trans (zero_mul _).symm)))
  · exact h'

/-- Locality, together with invertibility of 2, gives at most two signs. -/
theorem two_signs {u v e : R} (hu : IsUnit u) (h2 : IsUnit (2 : R))
    (x y : Rˣ) (hx : e * (u * (x : R)^2 - v) = 0)
    (hy : e * (u * (y : R)^2 - v) = 0) :
    e * ((x : R) - y) = 0 ∨ e * ((x : R) + y) = 0 := by
  have h : e * ((x : R) - y) * ((x : R) + y) = 0 := by
    apply hu.mul_left_cancel
    linear_combination hx - hy
  have hh : IsUnit (((x : R) - y) + ((x : R) + y)) := by
    rw [show ((x : R) - y) + ((x : R) + y) = 2 * (x : R) by ring]
    exact h2.mul x.isUnit
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh with h' | h'
  · right
    apply h'.mul_right_cancel
    rw [zero_mul, mul_right_comm]
    exact h
  · left
    exact h'.mul_right_cancel (h.trans (zero_mul _).symm)

end Algebra
end FourSelmer
