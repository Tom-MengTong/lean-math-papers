import PrimeGaps07998.ShiftResponse
import PrimeGaps07998.SharpError
import PrimeGaps07998.PhysicalInsertion

/-! Recover both factors of the finite polynomial from one product
index without collapsing any ordered pair. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Complex PositiveSide Finset

theorem double_eq {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) (N : ℕ) (f : Column) :
    double N f (window w a x) = ↑(form N (combined w a x) f f) := by
  rw [double,pairTerms,form,ofReal_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [ofReal_sum]
  refine sum_congr rfl fun e he => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have he' : 0 < e := (mem_Icc.mp he).1
  rw [ofReal_mul,← physical_shift hw hx ht (Nat.mul_pos hd' he'),Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),Real.sqrt_mul (by positivity)]
  unfold amp
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem one_eq {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) :
    physical (window w a x) = ↑(combined w a x 1) := by
  have h : translate (window w a x) 0 = window w a x := by ext; simp [translate]
  simpa only [Nat.cast_one,Real.sqrt_one,ofReal_one,inv_one,one_mul,Real.log_one,h]
    using physical_shift hw hx ht (r := 1) one_pos

theorem signed_eq {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) (N : ℕ) (f : Column) :
    ‖physical (window w a x) - double N f (window w a x)‖ =
      |remove N f (combined w a x)| := by
  rw [norm_sub_rev,double_eq hw hx ht,one_eq hw hx ht,← ofReal_sub,norm_real,
    Real.norm_eq_abs,remove]

end PrimeGaps.Sharp
