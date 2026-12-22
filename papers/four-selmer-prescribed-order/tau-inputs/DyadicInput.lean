import TauCeti.NumberTheory.Padics.SerreSigns
import NormInput

/-! The target at 2 can be any positive integer congruent to one modulo eight. -/
open TauCeti
namespace FourSelmer.Local

theorem target_square {b : ℕ} (hb : b % 8 = 1) {u : ℚ_[2]ˣ} (hu : (u : ℚ_[2]) = b) :
    IsSquare u := by
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have hi := PadicInt.isUnit_natCast_of_coprime (p := 2) (Nat.coprime_two_left.2 ho)
  have hm : hi.unit ∈ unitsPrincipal 2 3 := by
    rw [mem_unitsPrincipal_iff_toZModPow, IsUnit.unit_spec, map_natCast]
    change (b : ZMod 8) = 1
    rw [← ZMod.natCast_mod b 8, hb, Nat.cast_one]
  have h := (isSquare_coe_iff_mem_unitsPrincipal_three hi.unit).2 hm
  rw [IsUnit.unit_spec] at h
  rw [← Units.isSquare_coe_iff, hu]
  exact_mod_cast h

theorem dyadic_target (a : ℚ_[2]ˣ) {b : ℕ} (hb : b % 8 = 1)
    {u : ℚ_[2]ˣ} (hu : (u : ℚ_[2]) = b) : hilbertSymbol a u = 1 :=
  hilbertSymbol_eq_one_of_isSquare_right a (target_square hb hu)

#print axioms dyadic_target
end FourSelmer.Local
