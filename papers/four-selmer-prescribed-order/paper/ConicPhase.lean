import QuadraticPhase
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Quadratic phases for the rectangle lemma. The cancellation of the
two Legendre factors is pointwise in the nonzero multiplier. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def G (v : ZMod p) : ℂ := ∑ x : ZMod p, ZMod.stdAddChar (v*x^2)
def twist (v a : ZMod p) := ∑ x : ZMod p, ZMod.stdAddChar (v*x^2 + a*x)

theorem square_sum (hp : p ≠ 2) (f : ZMod p → ℂ) :
    ∑ x : ZMod p, f (x^2) = ∑ y : ZMod p, ((quadraticChar (ZMod p) y:ℂ)+1) * f y := by
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [← sum_fiberwise univ (fun x : ZMod p => x^2) (fun x => f (x^2))]
  refine sum_congr rfl fun y _ => ?_
  have he : (univ.filter fun x : ZMod p => x^2=y) =
      {x : ZMod p | x^2=y}.toFinset := by ext; simp
  have hu := congrArg (fun t : ℤ => (t:ℂ)) (quadraticChar_card_sqrts hc y)
  push_cast at hu
  rw [← hu,← he,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2

theorem gauss_char (hp : p ≠ 2) {v : ZMod p} (hv : v ≠ 0) :
    G v = ∑ x : ZMod p, (quadraticChar (ZMod p) x:ℂ) * ZMod.stdAddChar (v*x) := by
  have hz : (∑ x : ZMod p, ZMod.stdAddChar (v*x)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hv)
  unfold G
  rw [square_sum hp (fun z => ZMod.stdAddChar (v*z))]
  simp only [add_mul,one_mul,sum_add_distrib,hz,add_zero]

theorem gauss_scale (hp : p ≠ 2) {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    G (u*v) = (quadraticChar (ZMod p) u:ℂ) * G v := by
  rw [gauss_char hp (mul_ne_zero hu hv),gauss_char hp hv]
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu)
      (fun x => (quadraticChar (ZMod p) x:ℂ) * ZMod.stdAddChar (v*x))]
  rw [mul_sum]
  have hs : (quadraticChar (ZMod p) u:ℂ)^2 = 1 := by
    exact_mod_cast quadraticChar_sq_one hu
  refine sum_congr rfl fun x _ => ?_
  change _ = _ * ((quadraticChar (ZMod p) (u*x):ℂ) * ZMod.stdAddChar (v*(u*x)))
  rw [map_mul (quadraticChar (ZMod p)) u x,Int.cast_mul,← mul_assoc,← mul_assoc,← sq,hs,one_mul]
  rw [show u*v*x = v*(u*x) by ring]

theorem gauss_pair (hp : p ≠ 2) {A u : ZMod p} (hA : A ≠ 0) (hu : u ≠ 0) :
    G u * G (-u*A) = G (1 : ZMod p) * G (-A) := by
  have h1 : G u = (quadraticChar (ZMod p) u:ℂ) * G (1 : ZMod p) := by
    simpa only [mul_one] using gauss_scale hp hu one_ne_zero
  have hs : (quadraticChar (ZMod p) u:ℂ)^2 = 1 := by
    exact_mod_cast quadraticChar_sq_one hu
  rw [h1,show -u*A = u*(-A) by ring,gauss_scale hp hu (neg_ne_zero.mpr hA)]
  rw [mul_mul_mul_comm,← sq,hs,one_mul]

private theorem shifted {K : Type} [Field K] (h2 : (2:K) ≠ 0)
    {u : K} (hu : u ≠ 0) (a x : K) :
    u*x^2 + a*x = -(a^2/(4*u)) + u * (x + a/(2*u))^2 := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  field_simp
  ring

theorem complete_square (h2 : (2:ZMod p) ≠ 0) {u : ZMod p} (hu : u ≠ 0)
    (a : ZMod p) :
    twist u a = ZMod.stdAddChar (-(a^2/(4*u))) * G u := by
  unfold G twist
  rw [← Equiv.sum_comp (Equiv.addRight (a/(2*u))) (fun x => ZMod.stdAddChar (u*x^2)),
    mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul]
  exact congrArg ZMod.stdAddChar (shifted h2 hu a x)

theorem gauss_norm (h2 : (2:ZMod p) ≠ 0) {u : ZMod p} (hu : u ≠ 0) :
    ‖G u‖ ≤ Real.sqrt p := by
  simpa [G] using quadratic_bound 0 u 0 1 (by simp) (isUnit_iff_ne_zero.mpr (mul_ne_zero h2 hu))

#print axioms gauss_pair
#print axioms complete_square
#print axioms gauss_norm
end
end FourSelmer.Conic
