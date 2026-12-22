import PadUnit
/-! Unit squareclasses and Hilbert symbols can be compared by reduction,
including when the target has odd valuation. -/
open TauCeti FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {p : ℕ} [Fact p.Prime] {u v : ℤ_[p]} {b : ℚ_[p]}

lemma local_square (hp : p ≠ 2) (hu : PadicInt.toZMod u ≠ 0)
    (hs : IsSquare (PadicInt.toZMod u)) : IsSquare (u:ℚ_[p]) := by
  have hx := _root_.Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq
    (a := Units.mk0 (u:ℚ_[p]) (lift_nz hu))
    (u := (lift_unit hu).unit) (by simp)
  have he := hilbertSymbol_eq_one_iff_isSquare_of_valuation_zero_of_isUniformizer
    (_root_.Padic.isUnit_two_integerRing hp) hx (TauCeti.Padic.isUniformizer_natCast_self p)
  rw [← Units.isSquare_coe_iff, Units.val_mk0] at he
  apply he.mp
  apply Units.ext
  have ht := H_target hp hu
  rw [H_nonzero (lift_nz hu) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    ch_eq,(quadraticChar_one_iff_isSquare hu).mpr hs] at ht
  exact Int.cast_injective (α:=ℂ) ht

lemma same_class (hp : p ≠ 2) (hu : PadicInt.toZMod u ≠ 0)
    (he : PadicInt.toZMod u = PadicInt.toZMod v) (hb : b ≠ 0) :
    H p u b = H p v b := by
  have hv := he ▸ hu
  have hs : IsSquare (((u*v:ℤ_[p]):ℚ_[p])) :=
    local_square hp (by rw [map_mul,←he]; exact mul_ne_zero hu hu)
      (by rw [map_mul,←he]; exact ⟨_,rfl⟩)
  rw [PadicInt.coe_mul] at hs
  have hi := H_square_left (mul_ne_zero (lift_nz hu) (lift_nz hv)) hb hs
  rw [H_mul] at hi
  calc
    _ = H p u b * (H p v b * H p v b) := by rw [H_self (lift_nz hv) hb,mul_one]
    _ = _ := by rw [← mul_assoc,hi,one_mul]

#print axioms same_class
end
end FourSelmer.Place
