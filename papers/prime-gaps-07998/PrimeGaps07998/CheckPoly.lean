import PrimeGaps07998.Blocks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Polynomial cost on a cell in the rescaled coordinate y ∈ [-D,D]. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open Finset MeasureTheory

def pval (b : ℕ → ℤ) (y : ℝ) : ℝ := ∑ n ∈ range 12, (b n:ℝ) * y^n

@[fun_prop] theorem pval_cont (b : ℕ → ℤ) : Continuous (pval b) := by
  unfold pval
  fun_prop

theorem val_eq (b : ℕ → ℤ) (x : ℤ) : (val b x:ℝ) = pval b x := by
  rw [val,isum_eq,pval]
  push_cast
  rfl

theorem pow_difference {x y : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D) (n : ℕ) :
    |x^n-y^n| ≤ (n:ℝ)*D^(n-1)*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : |x^n| ≤ (D:ℝ)^n := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx n
    rw [show x^(n+1)-y^(n+1) = x^n*(x-y)+y*(x^n-y^n) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (mul_le_mul hy ih (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_
    rw [Nat.add_sub_cancel,Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      apply le_of_eq
      ring

theorem slope_eq (b : ℕ → ℤ) :
    (slope b : ℝ) = ∑ n ∈ range 12, |(b n:ℝ)| * n * D^(n-1) := by
  rw [slope,nsum_eq,Nat.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Nat.cast_pow]

theorem variation (b : ℕ → ℤ) {x y : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D) :
    |pval b x - pval b y| ≤ (slope b:ℝ) * |x-y| := by
  rw [pval,pval,← sum_sub_distrib,slope_eq,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (pow_difference hx hy _) (abs_nonneg _)).trans ?_
  apply le_of_eq
  ring

end PrimeGaps.Fourier.Cert
