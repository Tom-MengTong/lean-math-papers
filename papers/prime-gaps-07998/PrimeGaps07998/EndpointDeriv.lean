import PrimeGaps07998.BlockedPairs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Differentiate the actual two-ended sum. No division by the interval
length is needed, so equality of the endpoints remains allowed. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Osc Real

def shiftW (W : ℤ → ℂ) (n : ℤ) := W n / (n:ℂ)
def shiftP (P : Pair → ℂ) (x : Pair) := P x * (slope x:ℂ)
def turn : ℂ := ((2*π:ℝ):ℂ)*Complex.I

theorem turn_bound : ‖turn‖ ≤ 8 := by
  rw [turn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_I,mul_one]
  linarith [pi_lt_four]

theorem wave_deriv (W : ℤ → ℂ) (P : Pair → ℂ) (X : ℝ) (n : ℤ) (x : Pair) :
    HasDerivAt (fun t => W n * wave t P n x)
      (turn * (shiftW W n * wave X (shiftP P) n x)) X := by
  have h := ((((hasDerivAt_id' X).mul_const (slope x)).div_const (n:ℝ)).const_mul π).const_mul 2
  have h' := ((h.ofReal_comp.mul_const Complex.I).cexp.const_mul (P x)).const_mul (W n)
  unfold shiftW shiftP wave e turn
  convert h' using 1
  push_cast
  ring

theorem raw_deriv (W : ℤ → ℂ) (P : Pair → ℂ) (U : Finset Pair) (X : ℝ) (a b : ℤ) :
    HasDerivAt (fun t => raw t W P U a b)
      (turn * raw X (shiftW W) (shiftP P) U a b) X := by
  simp only [raw,cell,mul_sum]
  exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun x _ => wave_deriv W P X n x

variable {K R A B D : ℝ} {U : Finset Pair} {a b : ℤ} {P : Pair → ℂ} {W : ℤ → ℂ}

theorem Box.shift (h : Box U K R) (hb : 0 ≤ B) (hp : ∀ x ∈ U, ‖P x‖ ≤ B) :
    ∀ x ∈ U, ‖shiftP P x‖ ≤ B*(2*K/R) := by
  intro x hx
  have hr := h.r
  have hk := h.k
  rw [shiftP,norm_mul,Complex.norm_real,Real.norm_eq_abs,slope,abs_of_nonneg (by positivity)]
  exact mul_le_mul (hp x hx)
    (div_le_div₀ (by positivity) (h.fst x hx).2 (by positivity) (h.snd x hx).1)
    (by positivity) hb

theorem Row.shift (h : Row A a b) (hd : 0 ≤ D) (hw : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ∀ n ∈ Icc a b, ‖shiftW W n‖ ≤ D/A := by
  intro n hn
  have ha := h.pos
  have he : A ≤ (n:ℝ) := h.lo.trans (Int.cast_le.mpr (mem_Icc.mp hn).1)
  rw [shiftW,norm_div,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < (n:ℝ))]
  exact div_le_div₀ hd (hw n hn) (by positivity) he

end PrimeGaps.Ratios
