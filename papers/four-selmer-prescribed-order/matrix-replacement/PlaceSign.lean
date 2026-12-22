import OddInput
import DyadicInput
import Mathlib.Analysis.Complex.Basic

/-! Actual Hilbert symbols at the finite places. The extension by zero
lets the two slots be written as elements of the field. -/
open TauCeti
noncomputable section
open scoped Classical
namespace FourSelmer.Place
variable {p : ℕ} [Fact p.Prime] {x y z : ℚ_[p]}

def H (p : ℕ) [Fact p.Prime] (x y : ℚ_[p]) : ℂ :=
  if h : x ≠ 0 ∧ y ≠ 0 then
    ((hilbertSymbol (Units.mk0 x h.1) (Units.mk0 y h.2) : ℤˣ) : ℤ)
  else 0

lemma H_nonzero (hx : x ≠ 0) (hy : y ≠ 0) :
    H p x y = (((hilbertSymbol (Units.mk0 x hx) (Units.mk0 y hy) : ℤˣ) : ℤ) : ℂ) :=
  dite_eq_left ⟨hx,hy⟩

@[simp] lemma H_left_zero (y : ℚ_[p]) : H p 0 y = 0 := by simp [H]
@[simp] lemma H_right_zero (x : ℚ_[p]) : H p x 0 = 0 := by simp [H]

lemma H_comm (x y : ℚ_[p]) : H p x y = H p y x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [H_nonzero hx hy,H_nonzero hy hx,hilbertSymbol_comm]

lemma H_mul (x y z : ℚ_[p]) : H p (x*y) z = H p x z * H p y z := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hz : z = 0
  · simp [hz]
  have e : Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
    Units.ext rfl
  rw [H_nonzero (mul_ne_zero hx hy) hz,H_nonzero hx hz,H_nonzero hy hz,e,
    hilbertSymbol_mul_left (by norm_num : (2:ℚ_[p]) ≠ 0),Units.val_mul,Int.cast_mul]

lemma H_mul_right (x y z : ℚ_[p]) : H p x (y*z) = H p x y * H p x z := by
  rw [H_comm,H_mul,H_comm y,H_comm z]

lemma H_square_left (hx : x ≠ 0) (hy : y ≠ 0) (hs : IsSquare x) : H p x y = 1 := by
  rw [H_nonzero hx hy,hilbertSymbol_eq_one_of_isSquare_left
    (Units.isSquare_coe_iff.mp (show IsSquare ((Units.mk0 x hx:ℚ_[p]ˣ):ℚ_[p]) from hs))]
  simp

lemma H_square_right (hx : x ≠ 0) (hy : y ≠ 0) (hs : IsSquare y) : H p x y = 1 := by
  rw [H_comm,H_square_left hy hx hs]

lemma H_self (hx : x ≠ 0) (hy : y ≠ 0) : H p x y * H p x y = 1 := by
  rw [← H_mul,H_square_left (mul_ne_zero hx hx) hy ⟨x,rfl⟩]

lemma H_div (x : ℚ_[p]) (hy : y ≠ 0) (hz : z ≠ 0) :
    H p (x/y) z = H p x z * H p y z := by
  rw [← H_mul]
  conv_rhs => rw [← div_mul_cancel₀ x hy]
  rw [H_mul,H_mul,mul_assoc,H_self hy hz,mul_one]

lemma H_pm (hx : x ≠ 0) (hy : y ≠ 0) : H p x y = 1 ∨ H p x y = -1 :=
  sq_eq_one_iff.mp (by rw [sq,H_self hx hy])

#print axioms H_mul
#print axioms H_div
end FourSelmer.Place
