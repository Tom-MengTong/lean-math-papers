import PrimeGaps07998.WindowBox

/-! The infinite series has an exact finite realization. The n = 0
convention for the logarithm is harmless because its weight is zero. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Finset PositiveSide Complex
open scoped ArithmeticFunction

theorem window_atoms {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (hx : 0 < x) (ht : 0 < bandwidth a x) :
    ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ |coord a x n| ≤ 6) ∧
      (primeSum (window w a x)).re = ∑ n ∈ S, wt n * w (coord a x n) := by
  let m := ⌊Real.exp (Real.log x + 7/bandwidth a x)⌋₊
  let S := (Icc 1 m).filter fun n => |coord a x n| ≤ 6
  have h (n : ℕ) : window w a x (Real.log n) = (w (coord a x n):ℂ) := by
    rw [coord_eq hx ht]
    rfl
  refine ⟨S,fun n hn => ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩,?_⟩
  rw [primeSum,tsum_eq_sum (s := S)]
  · simp only [h,← ofReal_mul,← ofReal_sum,ofReal_re,wt]
  intro n hn
  by_cases h0 : n = 0
  · simp [h0]
  have hn' : 0 < n := Nat.pos_of_ne_zero h0
  by_cases hv : |coord a x n| ≤ 6
  · exfalso
    apply hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn',Nat.le_floor ?_⟩,hv⟩
    rw [← Real.log_le_iff_le_exp (by positivity),← sub_le_iff_le_add',le_div_iff₀ ht]
    have hu := (abs_le.mp hv).2
    unfold coord at hu
    linarith
  rw [h,hw.vanishes _ (le_of_not_ge hv),ofReal_zero,mul_zero]

end PrimeGaps.Wings
