module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
Polynomial identities used in the tangent and residue-symbol calculations.
Coordinates are ordered as in the manuscript. All denominators in the tangent
and norm identities are cleared. Local solubility and reciprocity are external.
-/
namespace CasselsMoments.Local
variable {K : Type*} [CommRing K]

/-- The affine tangent factorization at primes of b. -/
theorem tangent (A S H i b z y : K)
    (norm : (A+i*S)*(A-i*S) = b*H^2)
    (point : b*z^2 = (y-i)*(y+i)) :
    2*(y-i)*H^2*(b*H*z-A*y+i^2*S) =
      -(A+i*S)*((A-i*S)*z-H*(y-i))^2 := by
  apply sub_eq_zero.mp
  calc
    _ = ((A+i*S)*(A-i*S)-b*H^2)*((A-i*S)*z^2-2*z*H*(y-i)) +
        (A-i*S)*H^2*(b*z^2-(y-i)*(y+i)) := by ring
    _ = 0 := by rw [norm, point]; ring

/-- Numerator norm for 1-z_q, with denominator norm -h S² T². -/
theorem residue_norm (A S H Y U T b h : K)
    (p : A^2-b*H^2 = -h*S^2) (r : Y^2-b*U^2 = -h*T^2) :
    (A*T-Y*S)^2-b*(H*T+U*S)^2 = -2*S*T*(A*Y+b*H*U+h*S*T) := by
  calc
    _ = (A^2-b*H^2)*T^2 + (Y^2-b*U^2)*S^2 - 2*S*T*(A*Y+b*H*U) := by ring
    _ = _ := by rw [p, r]; ring

/-- Gram determinant for three isotropic rows (A,-H,S), (Y,U,T), (y,x,t). -/
theorem gram (A H S Y U T y x t b h : K)
    (p : A^2-b*H^2+h*S^2 = 0)
    (r : Y^2-b*U^2+h*T^2 = 0)
    (w : y^2-b*x^2+h*t^2 = 0) :
    2*(A*Y+b*H*U+h*S*T)*(A*y+b*H*x+h*S*t)*(Y*y-b*U*x+h*T*t) =
      -b*h*(A*(U*t-T*x)+H*(Y*t-T*y)+S*(Y*x-U*y))^2 := by
  have det :
      (A^2-b*H^2+h*S^2)*(Y^2-b*U^2+h*T^2)*(y^2-b*x^2+h*t^2)
      - (A^2-b*H^2+h*S^2)*(Y*y-b*U*x+h*T*t)^2
      - (Y^2-b*U^2+h*T^2)*(A*y+b*H*x+h*S*t)^2
      - (y^2-b*x^2+h*t^2)*(A*Y+b*H*U+h*S*T)^2
      + 2*(A*Y+b*H*U+h*S*T)*(A*y+b*H*x+h*S*t)*(Y*y-b*U*x+h*T*t) =
      -b*h*(A*(U*t-T*x)+H*(Y*t-T*y)+S*(Y*x-U*y))^2 := by ring
  simpa only [p, r, w, zero_mul, sub_zero, zero_add] using det

section Torus
variable {L : Type*} [Field L]

private theorem norm_power (n : ℕ) {z : L} (hz : z ≠ 0) :
    ((1-z)*(1-z⁻¹))^n * z^n = (-1)^n * (1-z)^(2*n) := by
  have eq : (1-z)*(1-z⁻¹)*z = -1*(1-z)^2 := by field_simp; ring
  rw [← mul_pow, eq, mul_pow, pow_mul]

/-- Split residue algebra. q = 2n+1 and z is the first component. -/
theorem split_phase (n : ℕ) {z : L} (hz : z ≠ 0)
    (hord : z^(2*n) = 1) (hf : (1-z)^(2*n) = 1) :
    ((1-z)*(1-z⁻¹))^n = (-1)^n * z^n := by
  apply mul_right_cancel₀ (pow_ne_zero n hz)
  rw [norm_power n hz, hf, mul_one, mul_assoc, ← pow_add, ← two_mul, hord, mul_one]

/-- Inert residue algebra. q = 2n+1 and Frobenius inverts z. -/
theorem inert_phase (n : ℕ) {z : L} (hz : z ≠ 0) (hne : 1-z ≠ 0)
    (hf : (1-z)^(2*n+1) = 1-z⁻¹) (hord : z^(2*(n+1)) = 1) :
    ((1-z)*(1-z⁻¹))^n = (-1)^(n+1) * z^(n+1) := by
  have h : (1-z)^(2*n) * z = -1 := by
    apply mul_right_cancel₀ hne
    rw [mul_right_comm, ← pow_succ, hf]
    field_simp
    ring
  apply mul_right_cancel₀ (pow_ne_zero (n+1) hz)
  rw [mul_assoc, ← pow_add, ← two_mul, hord, mul_one]
  rw [pow_succ z, ← mul_assoc, norm_power n hz, mul_assoc, h, pow_succ]

/-- For the split algebra take either component of a norm-one pair. -/
theorem finite_split (n : ℕ) [Fintype L] (card : Fintype.card L = 2*n+1)
    {z : L} (hz : z ≠ 0) (hne : z ≠ 1) :
    ((1-z)*(1-z⁻¹))^n = (-1)^n * z^n := by
  apply split_phase n hz
  · simpa [card] using FiniteField.pow_card_sub_one_eq_one z hz
  · simpa [card] using
      FiniteField.pow_card_sub_one_eq_one (1-z) (sub_ne_zero.mpr (Ne.symm hne))

/-- The inert case, using Frobenius in prime characteristic and z^(q+1) = 1. -/
theorem finite_inert (n q : ℕ) [Fact q.Prime] [CharP L q] (odd : q = 2*n+1)
    {z : L} (hz : z ≠ 0) (hne : z ≠ 1) (norm : z^(q+1) = 1) :
    ((1-z)*(1-z⁻¹))^n = (-1)^(n+1) * z^(n+1) := by
  apply inert_phase n hz (sub_ne_zero.mpr (Ne.symm hne))
  · rw [← odd, sub_pow_char, one_pow]
    have hf : z^q = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, norm])
    rw [hf]
  · rw [show 2*(n+1) = q+1 by omega, norm]

end Torus
end CasselsMoments.Local
