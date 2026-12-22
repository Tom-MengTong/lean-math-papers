import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-! Relate the bit read in Section 2 to the local symbol in Section 4.
The uniformizer occupies the second slot. -/
open TauCeti
namespace FourSelmer.Local

theorem odd_target {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {s : ℤ} (hs : ¬ (q : ℤ) ∣ s) :
    hilbertSymbol (Units.mk0 (s : ℚ_[q]) (Int.cast_ne_zero.2 fun h ↦ hs (h ▸ dvd_zero _)))
      (Units.mk0 (q : ℚ_[q]) (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero)) = 1 ↔
        IsSquare (s : ℚ_[q]) := by
  rw [TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hq hs,
    ← TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym hq hs]
  constructor
  · intro h; rw [h]; rfl
  · exact fun h => Units.ext h

#print axioms odd_target
#print axioms TauCeti.Padic.hilbertSymbol_formula_of_ne_two
end FourSelmer.Local
