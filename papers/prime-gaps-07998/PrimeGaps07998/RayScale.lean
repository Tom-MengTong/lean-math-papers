import PrimeGaps07998.CosTaylor
import PrimeGaps07998.Blocks

/-! The rational denominators used by the two Taylor expansions.
In both cases the quotient of factorials is taken exactly. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Real Nat
namespace PrimeGaps.Fourier.Cert

theorem posW : 0 < (W:ℝ) := by norm_num [W,N,Q]
theorem posE : 0 < (E:ℝ) := by norm_num [E,W,N,Q,D]
theorem posD : 0 < (D:ℝ) := by norm_num [D]
theorem posT : 0 < (T:ℝ) := by norm_num [T]
theorem posL : 0 < (L:ℝ) := by exact_mod_cast Nat.factorial_pos 12
theorem posBase : 0 < (base:ℝ) := by
  rw [base,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  exact mul_pos (mul_pos (pow_pos posE _) posL) posT
theorem posUnit : 0 < (unit:ℝ) := by norm_num [unit]
theorem posDen : 0 < (den:ℝ) := by
  rw [den,Nat.cast_mul]
  exact mul_pos posBase posUnit
theorem posRay : 0 < (rayDen:ℝ) := by
  rw [rayDen,Nat.cast_mul,Nat.cast_pow]
  exact mul_pos (by exact_mod_cast Nat.factorial_pos 48) (pow_pos posW _)

theorem exact_ratio (A B m d n : ℕ) (hb : 0 < (B:ℝ)) (hm : n ≤ m) (hd : n ≤ d) :
    (↑(A^n * B^(m-n) * (d ! / n !) : ℕ) : ℝ) / (B^m * (d ! : ℝ)) =
      ((A:ℝ)/B)^n / n ! := by
  have hp : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq : 0 < (d ! : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_div (Nat.factorial_dvd_factorial hd) hp.ne',pow_sub₀ _ hb.ne' hm,div_pow]
  field_simp

theorem cos_four (n : ℕ) :
    Real.cos ((n:ℝ)*(π/2)) =
      if n%2=1 then 0 else if n%4=0 then 1 else -1 := by
  have hh : (n:ℝ) = (n%4:ℕ) + (n/4:ℕ)*4 := by exact_mod_cast (by omega : n = n%4+n/4*4)
  rw [show (n:ℝ)*(π/2) = ↑(n%4)*(π/2) + ↑(n/4)*(2*π) by
    conv_lhs => rw [hh]
    ring,Real.cos_add_nat_mul_two_pi]
  rcases (by omega : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3) with h | h | h | h
  · norm_num [h,show n%2=0 by omega]
  · norm_num [h,show n%2=1 by omega]
  · rw [show ↑(n%4)*(π/2) = π by rw [h]; push_cast; ring]
    norm_num [h,show n%2=0 by omega]
  · rw [show ↑(n%4)*(π/2) = π/2 + π by rw [h]; push_cast; ring]
    norm_num [Real.cos_add_pi,show n%2=1 by omega]

theorem ray_term_eq (k n : ℕ) (hn : n < 48) :
    (rayTerm k n : ℝ) / rayDen =
      Real.cos ((n:ℝ)*(π/2)) * (((R*k:ℕ):ℝ)/W)^n / n ! := by
  have h := exact_ratio (R*k) W 47 48 n posW (by omega) hn.le
  unfold rayTerm rayDen
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm (↑(48 !):ℝ),cos_four]
  split_ifs <;> simp only [Int.cast_natCast,Int.cast_neg,Int.cast_zero,neg_div,zero_div,
    one_mul,zero_mul,neg_mul,h]

theorem ray_sum_eq (k : ℕ) :
    (isum (rayTerm k) 48:ℝ) / rayDen = localPoly 0 (((R*k:ℕ):ℝ)/W) 48 := by
  rw [isum_eq,Int.cast_sum,Finset.sum_div,localPoly]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [zero_add,ray_term_eq k n (mem_range.mp hn)]

end PrimeGaps.Fourier.Cert
