module

public import CasselsArithmetic.GeometricReduction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
variable {p d : ℕ} [hp : Fact p.Prime] {r : Row}
set_option maxHeartbeats 345000

/-- The numerator is prime to every prime divisor of WN. -/
theorem prime_to (cr : Certified r d) (v : p ∈ r.bad) :
    ¬(p : ℤ) ∣ top r := by
  obtain ⟨h,u⟩ := valid cr v
  have f : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact pow_ne_zero _ (two h)
  have k : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 4^2 by norm_num]
    exact pow_ne_zero _ f
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [top,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_sub]
  apply pow_ne_zero
  apply mul_ne_zero k
  rcases v.1.dvd_mul.mp v.2 with n|w
  · have e : (c r : ZMod p) = 0 := by
      simp only [c,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
        (ZMod.natCast_eq_zero_iff _ _).mpr n,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [e,mul_zero,sub_zero]
    exact mul_ne_zero f (pow_ne_zero 2 u)
  have e : (b r : ZMod p) = 0 := by
    simp only [b,Int.cast_mul,Int.cast_pow,w_zero.mpr w,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero]
  rw [← relation,Int.cast_sub,Int.cast_pow,Int.cast_mul,e,mul_zero,sub_zero,
      show (4:ZMod p) * (r.a : ZMod p)^2 - 3 * (r.a : ZMod p)^2 = (r.a : ZMod p)^2 by ring]
  exact pow_ne_zero 2 u

end Geometric
end
end CasselsRelations.Arith
