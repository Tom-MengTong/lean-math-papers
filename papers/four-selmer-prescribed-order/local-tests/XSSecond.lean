import XSShift
import XSFirst

/-! Second application. The outer root distance has the opposite sign
and the bounded real interval forces the third coordinate positive.
This time the test at p must precede elimination at the odd slope primes. -/
namespace FourSelmer.Local
variable {p N D L K : ℕ} {U V a b c : ℚ}

lemma times_slope (hl : L%8 = 1 ∨ L%8 = 7) (hp : p%8 = 3 ∨ p%8 = 5) :
    (L*p)%8 = 3 ∨ (L*p)%8 = 5 := by
  rw [Nat.mul_mod]
  rcases hl with h|h <;> rcases hp with v|v <;> rw [h,v] <;> decide

theorem SplitRow.second (g : SplitRow p N D L K U V)
    (hp : p%8 = 3 ∨ p%8 = 5) (hl : L%8 = 1 ∨ L%8 = 7)
    (w : -(U+V) = ↑(2*D*K)) (hk : ∃ j, K = 2^j)
    (hs : (L = 1 ∧ K = 2) ∨ (8 ∣ K ∧ IsSquare K))
    (hb : ∀ r : ℕ, r.Prime → r ∣ L → r%8=3 ∨ r%8=5) :
    OldCondition p D L K U V := by
  let _ : Fact p.Prime := ⟨g.prime⟩
  intro a b c t f h s
  have hw : U+V < 0 := by
    rw [←neg_pos,w]
    exact Nat.cast_pos.mpr (by have := g.sf.ne_zero;have := g.shift;positivity)
  have hu : 0 < U := by
    rw [g.left]
    exact Nat.cast_pos.mpr (by have := g.sf.ne_zero;have := g.prime.pos;have := g.slope;positivity)
  have v : V < 0 := by linarith
  have cp : 0 < c := by
    exact_mod_cast t.at_real.positive_third (by exact_mod_cast v) (by exact_mod_cast hw)
  have sc := (h.power_two hk).positive_of_odd_test ((strip_pos D c).mpr cp)
    (nonresidue_two hp) s
  have sa := g.remove_slope w t hs hk hb f sc
  have q := times_slope hl hp
  refine ⟨?_,sc⟩
  rcases hs with ⟨_,e⟩|⟨e,_⟩
  · exact g.gap_test w t e sa q sc
  exact g.deep_test t e sa q

#print axioms SplitRow.first
#print axioms SplitRow.second
end FourSelmer.Local
