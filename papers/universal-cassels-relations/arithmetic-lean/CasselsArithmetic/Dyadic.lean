module

public import CasselsArithmetic.Units

@[expose] public section
/-! Dyadic tests used for the two scalar representatives.
The odd inputs congruent to one modulo four have class 1 or 5. -/
namespace CasselsRelations.Arith
open Polynomial

theorem square_eight {z : ℤ} (h : z ≡ 1 [ZMOD 8]) : IsSquare (z : ℚ_[2]) := by
  obtain ⟨k,hk⟩ := h.dvd
  have d : (1 : ℤ_[2]) - (z : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * ((2 * k : ℤ) : ℤ_[2]) := by
    have e := congrArg (fun t : ℤ => (t : ℤ_[2])) hk
    push_cast at e ⊢
    rw [e]
    ring
  have u : ‖((2 * k : ℤ) : ℤ_[2])‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd _).mpr (dvd_mul_right _ _)
  let f : ℤ_[2][X] := X ^ 2 - C (z : ℤ_[2])
  have hsmall : ‖aeval (1 : ℤ_[2]) f‖ < ‖aeval (1 : ℤ_[2]) f.derivative‖ ^ 2 := by
    simp [f]
    rw [d,norm_mul,norm_pow,one_add_one_eq_two]
    exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr (by norm_num)) 2) u
  obtain ⟨x,hx,_⟩ := hensels_lemma hsmall
  have r : x^2 - z = 0 := by simpa [f] using hx
  exact ⟨x,by rw [← PadicInt.coe_intCast,← sub_eq_zero.mp r,sq,PadicInt.coe_mul]⟩

theorem mod_four_of_square {z : ℤ} (h : IsSquare (z : ℚ_[2])) :
    IsSquare (z : ZMod 4) := by
  obtain ⟨x,hx⟩ := h
  have le := PadicInt.norm_le_one (z : ℤ_[2])
  rw [PadicInt.norm_def,PadicInt.coe_intCast,hx,norm_mul] at le
  let y : ℤ_[2] := ⟨x,show ‖x‖ ≤ 1 by nlinarith⟩
  have e : (z : ℤ_[2]) = y*y := PadicInt.coe_inj.mp
    (by rw [PadicInt.coe_mul,PadicInt.coe_intCast]; exact hx)
  have s : IsSquare (PadicInt.toZModPow 2 (z : ℤ_[2])) :=
    IsSquare.map _ (show IsSquare (z : ℤ_[2]) from ⟨y,e⟩)
  rw [map_intCast] at s
  exact s

def atTwoSource (z : ℤ) := IsSquare (z : ℚ_[2]) ∨ IsSquare ((5*z : ℤ) : ℚ_[2])
def atTwoTarget (z : ℤ) := atTwoSource z ∨ atTwoSource (3*z)

theorem one_mod_four {z : ℤ} (h : (z : ZMod 4) = 1) : atTwoSource z := by
  have c : z ≡ 1 [ZMOD 4] :=
    (ZMod.intCast_eq_intCast_iff z 1 4).mp (by simpa using h)
  have t : z ≡ 1 [ZMOD 8] ∨ 5*z ≡ 1 [ZMOD 8] := by
    unfold Int.ModEq at *
    omega
  exact t.imp square_eight square_eight

theorem minus_mod_four {z : ℤ} (h : (z : ZMod 4) = -1) : ¬atTwoSource z := by
  have no : ¬ IsSquare (-1 : ZMod 4) := by decide
  rintro (a|a)
  · exact no (h ▸ mod_four_of_square a)
  · have sq := mod_four_of_square a
    rw [Int.cast_mul,h,show (↑(5:ℤ) : ZMod 4) * -1 = -1 by decide] at sq
    exact no sq

theorem target_odd {z : ℤ} (h : (z : ZMod 4) = 1 ∨ (z : ZMod 4) = -1) : atTwoTarget z := by
  rcases h with h|h
  · exact Or.inl (one_mod_four h)
  · right
    apply one_mod_four
    rw [Int.cast_mul,h]
    decide

end CasselsRelations.Arith
