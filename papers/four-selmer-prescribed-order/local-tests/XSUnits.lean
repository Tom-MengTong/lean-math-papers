import XDOld
import XDDigits

/-! Four rational squareclasses supported at two, and criteria for
distinguishing them using only one completion. -/
open Finset
namespace FourSelmer.Local
variable {p : ℕ} {a : ℚ}

lemma On.one_of_two (h : On 2 a) : On 1 a ∨ On 1 (a*2) := by
  have g := h.strip_all (by decide)
  have h₂ : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  rw [strip,cut,h₂,Finset.filter_singleton] at g
  by_cases e : padicValRat 2 a % 2 = 1
  · right;simpa [e,modulus] using g
  left;simpa [e,modulus] using g

lemma On.one_signed (h : On 1 a) : IsSquare a ∨ IsSquare (-a) := by
  rcases lt_or_gt_of_ne h.1 with e|e
  · exact .inr (h.negative.at_one (neg_pos.mpr e))
  exact .inl (h.at_one e)

lemma On.positive_of_odd_test (h : On 2 a) (pos : 0 < a)
    [Fact p.Prime] (ns : ¬ IsSquare (2:ℚ_[p])) (t : IsSquare (a:ℚ_[p])) :
    IsSquare a := by
  rcases h.one_of_two with g|g
  · exact g.at_one pos
  have u := sq_map (K:=ℚ_[p]) (g.at_one (by positivity))
  rw [Rat.cast_mul,Rat.cast_ofNat,mul_comm] at u
  exact False.elim (ns (sq_drop (Rat.cast_ne_zero.mpr h.1) u t))

lemma two_neg_one : ¬IsSquare (-1:ℚ_[2]) := by
  intro h
  have u := square_unit_mod_eight (show IsUnit (-1:ℤ_[2]) by simp) (by simpa)
  rw [map_neg,map_one] at u
  exact (by decide : -(1:ZMod (2^3)) ≠ 1) u

lemma unit_odd (hp : Odd p) : (p:ℚ_[2]).valuation = 0 := by
  have he : ¬2 ∣ p := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.odd_iff.mp hp];decide
  have g := Family.val_sign 2 (a:=(p:ℚ)) (b:=p) (.inl rfl)
  rw [multiplicity_eq_zero_of_not_dvd he,Int.natCast_zero] at g
  simpa only [Padic.valuation_ratCast,Rat.cast_natCast] using
    (show ((p:ℚ):ℚ_[2]).valuation = 0 by rw [Padic.valuation_ratCast,g])

lemma mod_eight (hp : p%8 = 3 ∨ p%8 = 5) :
    ¬ IsSquare (p:ℚ_[2]) ∧ ¬ IsSquare (-(p:ℚ_[2])) := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hi := PadicInt.isUnit_natCast_of_coprime (p := 2) (Nat.coprime_two_left.2 ho)
  constructor
  · intro h
    have he := square_unit_mod_eight hi (by rw [PadicInt.coe_natCast];exact h)
    rw [map_natCast] at he
    change (p:ZMod 8) = 1 at he
    rw [←ZMod.natCast_mod p 8] at he
    rcases hp with h|h <;> rw [h] at he <;> revert he <;> decide
  intro h
  have he := square_unit_mod_eight hi.neg (by rw [PadicInt.coe_neg,PadicInt.coe_natCast];exact h)
  rw [map_neg,map_natCast] at he
  change -(p:ZMod 8) = 1 at he
  rw [←ZMod.natCast_mod p 8] at he
  rcases hp with h|h <;> rw [h] at he <;> revert he <;> decide

#print axioms On.positive_of_odd_test
#print axioms two_neg_one
#print axioms mod_eight
end FourSelmer.Local
