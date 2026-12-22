import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A norm-conic tangent identity with the square root kept as a
variable. Its polynomial version includes the projective fibre t = 0.
The sign on gamma is chosen for the mixed tangent x - z. -/
namespace FourSelmer.Bridge
variable {K : Type*} [Field K]

def gamma (s a b n : K) : K := -(2*s)*(a+s*b)/n

theorem gamma_norm {s a b n h : K} (p : a^2-s^2*b^2 = n) (e : h^2 = -n)
    (ne : n ≠ 0) : gamma s a b n * gamma (-s) a b n = (2*s/h)^2 := by
  rw [div_pow,e,gamma,gamma,div_mul_div_comm]
  field_simp
  linear_combination -4*s^2*p

theorem gamma_ne [CharZero K] {s a b n : K} (p : a^2-s^2*b^2 = n)
    (ne : n ≠ 0) (r : s ≠ 0) : gamma s a b n ≠ 0 := by
  have i : (a+s*b)*(a-s*b) = n := by linear_combination p
  have j := left_ne_zero_of_mul (i.trans_ne ne)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) r)) j) ne

theorem tangent_identity {s a b n u v t : K} (p : a^2-s^2*b^2 = n)
    (q : u^2-s^2*v^2 = n*t^2) :
    2*(u+s*v)*(a+s*b)*(a*u-s^2*b*v-n*t) =
      n*(u+s*v-t*(a+s*b))^2 := by
  linear_combination (u+s*v)^2*p + (a+s*b)^2*q

theorem projective {s a b n u v t : K} (p : a^2-s^2*b^2 = n)
    (q : u^2-s^2*v^2 = n*t^2) (ne : n ≠ 0) (w : K) :
    s*(v+w)*(u+s*v)*gamma s a b n*(a*u-s^2*b*v-n*t) =
      -(v+w)*(s*(u+s*v-t*(a+s*b)))^2 := by
  unfold gamma
  field_simp
  linear_combination -s^2*(v+w)*tangent_identity p q

theorem affine {s a b n u v t : K} (p : a^2-s^2*b^2 = n)
    (q : u^2-s^2*v^2 = n*t^2) (ne : n ≠ 0) (w : K) :
    (s*(v+w)*(u+s*v)/t^2)*gamma s a b n*(a*u-s^2*b*v-n*t) =
      -(v+w)*(s*(u+s*v-t*(a+s*b))/t)^2 := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,projective p q ne,div_pow,mul_div_assoc]

/-- In the split fibre take u = s, v = w = 1. The scaled abscissa is
then (2s)^2. Both internal tangents and the mixed one stay nonzero. -/
theorem infinity {s a b n : K} (p : a^2-s^2*b^2 = n) (ne : n ≠ 0) :
    gamma s a b n * (a*s-s^2*b) = -2*s^2 := by
  unfold gamma
  field_simp
  linear_combination -2*s^2*p

#print axioms gamma_norm
#print axioms projective
#print axioms affine
#print axioms infinity
end FourSelmer.Bridge
