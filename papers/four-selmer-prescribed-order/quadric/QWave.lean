import ConicHarmonic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds
/-! Real frequency notation for the discrete circle method. -/
open Finset Real
open scoped ComplexConjugate
namespace FourSelmer.Arc
noncomputable section

def E (t : ℝ) := Complex.exp (Complex.I * ((2*π*t:ℝ):ℂ))
def remZ (t : ℝ) := t - round t
lemma E_add (x y : ℝ) : E (x+y) = E x * E y := by
  unfold E; rw [mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]
@[simp] lemma E_zero : E 0 = 1 := by simp [E]
@[simp] lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by simp [E,Complex.norm_exp]
lemma E_neg (x : ℝ) : E (-x) = conj (E x) := by
  rw [E,E,←Complex.exp_conj]; simp [map_ofNat]
lemma E_sub (x y : ℝ) : E (x-y) = E x * conj (E y) := by
  rw [sub_eq_add_neg,E_add,E_neg]
lemma E_int (n : ℤ) : E n = 1 := by
  rw [E,← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
lemma E_rem (x : ℝ) : E (remZ x) = E x := by
  rw [remZ,E_sub,E_int,map_one,mul_one]
lemma E_mod {m : ℕ} [NeZero m] (a : ℤ) :
    E ((a:ℝ)/m) = ZMod.stdAddChar (a:ZMod m) := by
  rw [E,ZMod.stdAddChar_coe]; congr 1; push_cast; ring

lemma chord (x : ℝ) : ‖E x-1‖ = 2*|sin (π*x)| := by
  rw [E,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),show 2*π*x/2=π*x by ring]

lemma E_max (x : ℝ) : ‖E x-1‖ ≤ 8*|x| := by
  rw [chord]
  have h := Real.abs_sin_le_abs (x:=π*x)
  rw [abs_mul,abs_of_pos pi_pos] at h
  linarith [mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg x)]

lemma E_min (x : ℝ) : 4*|remZ x| ≤ ‖E x-1‖ := by
  conv_rhs => rw [←E_rem x,chord]
  have he : |sin (π*remZ x)| = |sin (π*|remZ x|)| := by
    rcases le_total 0 (remZ x) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,Real.sin_neg,abs_neg]
  rw [he]
  have h := Real.mul_le_sin (x:=π*|remZ x|) (by positivity) (by
    simpa only [remZ,mul_one_div] using mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le)
  rw [show 2/π*(π*|remZ x|) = 2*|remZ x| by have := pi_pos; field_simp] at h
  linarith [le_abs_self (sin (π*|remZ x|))]

lemma E_dist (x y : ℝ) : ‖E x-E y‖ ≤ 8*|x-y| := by
  have h : E x - E y = E y * (E (x-y)-1) := by rw [mul_sub,←E_add,add_sub_cancel,mul_one]
  rw [h,norm_mul,norm_E,one_mul]; exact E_max _

#print axioms E_min
#print axioms E_max
end
end FourSelmer.Arc
