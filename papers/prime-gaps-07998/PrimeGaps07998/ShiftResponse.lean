import PrimeGaps07998.SharpAtoms
import PrimeGaps07998.ContinuousMain

/-! Exact real normalization of the translated pole and prime sum. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Filter MeasureTheory Finset PositiveSide Wings Complex
open scoped ArithmeticFunction

theorem log_root {n : ℕ} (hn : 0 < n) :
    Real.exp (Real.log n / 2) = Real.sqrt n := by
  rw [Real.exp_half,Real.exp_log (by positivity)]

theorem root_factor {a x : ℝ} (hx : 0 < x) (ht : 0 < bandwidth a x) {n : ℕ} (hn : 0 < n) :
    Real.exp (-((coord a x n+1)/bandwidth a x/2)) = Real.sqrt x / Real.sqrt n := by
  rw [coord,sub_add_cancel,mul_div_cancel_left₀ _ ht.ne',sub_div,neg_sub,Real.exp_sub,
    log_root hn,Real.exp_half,Real.exp_log hx]

theorem main_shift {r : ℕ} (hr : 0 < r) (w : ℝ → ℝ) (a x : ℝ) :
    (↑(Real.sqrt r) : ℂ)⁻¹ * mainTerm (translate (window w a x) (Real.log r)) =
      ↑((mainTerm (window w a x)).re / (r:ℝ)) := by
  have er : -I * (-I / 2) * ↑(Real.log r) = ↑(-(Real.log r / 2)) := by
    rw [← mul_div_assoc,neg_mul_neg,I_mul_I,ofReal_neg,ofReal_div,ofReal_ofNat]
    ring
  rw [← pole_plus,transform_translate,pole_plus,er,← ofReal_exp,Real.exp_neg,log_root hr]
  calc
    _ = ↑((Real.sqrt r)⁻¹ * ((mainTerm (window w a x)).re * (Real.sqrt r)⁻¹) : ℝ) := by
      rw [ofReal_mul,ofReal_mul,ofReal_inv]
      exact congrArg (fun z : ℂ => (↑(Real.sqrt r) : ℂ)⁻¹ * (z * (↑(Real.sqrt r) : ℂ)⁻¹))
        (window_real w a x)
    _ = _ := by
      congr 1
      rw [mul_left_comm,← sq,inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv]

theorem atom_value {a x : ℝ} (hx : 0 < x) (ht : 0 < bandwidth a x) {r n : ℕ}
    (hr : 0 < r) (hn : 0 < n) (w : ℝ → ℝ) :
    (↑(Real.sqrt r):ℂ)⁻¹ *
      (((Λ n / Real.sqrt n:ℝ):ℂ) * translate (window w a x) (Real.log r) (Real.log n)) =
      ↑(Λ n * thin w (bandwidth a x) (coord a x (r*n)) / Real.sqrt x) := by
  have e : Real.log n + Real.log r = Real.log (↑(r*n) : ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]
  rw [translate,e,thin,root_factor hx ht (Nat.mul_pos hr hn),Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg r),coord_eq hx ht,Nat.cast_mul]
  unfold window translate dilate freq
  rw [← ofReal_inv,← ofReal_mul,← ofReal_mul]
  congr 1
  have hp := Real.sqrt_pos.mpr hx
  field_simp

theorem prime_shift {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) {r : ℕ} (hr : 0 < r) :
    (↑(Real.sqrt r):ℂ)⁻¹ * primeSum (translate (window w a x) (Real.log r)) =
      ↑(response w a x r / Real.sqrt x) := by
  rw [primeSum,tsum_eq_sum (s := cap a x r 6)]
  · rw [Finset.mul_sum,response,Finset.sum_div,ofReal_sum]
    exact sum_congr rfl fun n hn => atom_value hx ht hr (mem_Icc.mp hn).1 _
  · intro n hn
    by_cases h : n = 0
    · simp [h]
    have hn' := Nat.pos_of_ne_zero h
    have he := (cap_iff hx ht hr hn').not.mp hn
    have hv := hw.vanishes _ ((lt_of_not_ge he).le.trans (le_abs_self _))
    have hl : Real.log n + Real.log r = Real.log (↑(r*n) : ℝ) := by
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]
    rw [coord_eq hx ht] at hv
    rw [translate,hl,window,translate,dilate,freq,hv,ofReal_zero,mul_zero]

def combined (w : ℝ → ℝ) (a x : ℝ) (r : ℕ) :=
  (mainTerm (window w a x)).re / (r:ℝ) - response w a x r / Real.sqrt x

theorem physical_shift {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ} (hx : 0 < x)
    (ht : 0 < bandwidth a x) {r : ℕ} (hr : 0 < r) :
    (↑(Real.sqrt r):ℂ)⁻¹ * physical (translate (window w a x) (Real.log r)) =
      ↑(combined w a x r) := by
  rw [physical,mul_sub,main_shift hr,prime_shift hw hx ht hr,combined,ofReal_sub]

end PrimeGaps.Sharp
