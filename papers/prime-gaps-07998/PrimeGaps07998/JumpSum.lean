import PrimeGaps07998.JumpKernel
import PrimeGaps07998.Reciprocal
import PrimeGaps07998.ThirdTest
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Aggregating the error at both jumps. Positivity is used only on
the actual charging kernel, after estimating its trigonometric sum. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Osc Real

variable {A X : ℝ} {a b : ℤ} {J k H : ℕ}

theorem reciprocal_real (hx : X ≠ 0) (ha : 0 < A) (hl : A ≤ a)
    (hu : (b:ℝ)+1 ≤ 4*A) (hab : a ≤ b) (hk : 0 < k) :
    (∑ n ∈ Icc a b, (e (k * (X/n))).re) ≤
      480 * √(k:ℝ) * √(|X|/A) + 120 * A / √(|X|/A) * (1/√(k:ℝ)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h := reciprocal_second (mul_ne_zero hp.ne' hx) ha hl hu hab
  rw [abs_mul,abs_of_pos hp,mul_div_assoc,sqrt_mul hp.le] at h
  simp only [Osc.segment,Osc.sample,reciprocal,mul_div_assoc] at h
  rw [← Complex.re_sum]
  refine (Complex.re_le_norm _).trans (h.trans_eq ?_)
  ring

theorem icc_le (ha : 0 < A) (hl : A ≤ a) (hu : (b:ℝ)+1 ≤ 4*A) (hab : a ≤ b) :
    ((Icc a b).card:ℝ) ≤ 4*A := by
  have h := pad_card hab 0
  simp only [pad,Nat.cast_zero,sub_zero,add_zero] at h
  linarith

def jumpPrice (J : ℕ) (A X : ℝ) : ℝ :=
  4*A + 2*(480*J*√J*√(|X|/A) + 120*A/√(|X|/A)*(2*√J))

theorem sum_F (hx : X ≠ 0) (ha : 0 < A) (hl : A ≤ a)
    (hu : (b:ℝ)+1 ≤ 4*A) (hab : a ≤ b) (hh : H ∈ Icc 1 J) :
    (∑ n ∈ Icc a b, F H (X/n)) ≤ jumpPrice J A X := by
  obtain ⟨hh1,hj⟩ := mem_Icc.mp hh
  have hj' : (H:ℝ) ≤ J := by exact_mod_cast hj
  have hj'' := sqrt_le_sqrt hj'
  simp_rw [expansion (show 0 < H from hh1)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,sum_comm]
  unfold jumpPrice
  refine add_le_add (icc_le ha hl hu hab) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ k ∈ Icc 1 H, (480*√(J:ℝ)*√(|X|/A)+120*A/√(|X|/A)*(1/√(k:ℝ))) := by
      refine sum_le_sum (fun k hk => ?_)
      rw [← mul_sum]
      have hp : 0 < k := (mem_Icc.mp hk).1
      have hkj : (k:ℝ) ≤ J := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hj'
      refine (mul_le_mul_of_nonneg_left (reciprocal_real hx ha hl hu hab hp)
        (gain_le hk).1).trans ((mul_le_of_le_one_left (by positivity) (gain_le hk).2).trans ?_)
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hkj) (by norm_num)) (by positivity)) _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel,← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((sum_inverse_sqrt H).trans
        (mul_le_mul_of_nonneg_left hj'' (by norm_num))) (by positivity))
      exact (mul_le_mul_of_nonneg_right hj' (by positivity)).trans_eq (by ring)

def cost (J : ℕ) (A X : ℝ) : ℝ :=
  512/J * (4*A + jumpPrice J A X * (1+log J))

theorem sum_charge (hx : X ≠ 0) (ha : 0 < A) (hl : A ≤ a)
    (hu : (b:ℝ)+1 ≤ 4*A) (hab : a ≤ b) (J : ℕ) :
    (∑ n ∈ Icc a b, charge J (X/n)) ≤ cost J A X := by
  unfold charge cost jump
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add (icc_le ha hl hu hab) ?_) (by positivity)
  have hh := harmonic_le_one_add_log J
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by unfold jumpPrice; positivity))
  rw [mul_sum]
  refine sum_le_sum (fun h ht => ?_)
  simp only [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_F hx ha hl hu hab ht) (by positivity)

end PrimeGaps.Fejer
