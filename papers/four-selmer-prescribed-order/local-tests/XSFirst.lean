import XSFlip
import XSDepth
import XDLocal

/-! First application. The affine value is positive on the right
and the absolute slope is one. The old tests are simultaneous,
including arbitrary multiplicities in the odd shift. -/
namespace FourSelmer.Local
variable {p N D K : ℕ} {U V a b c : ℚ}

lemma EveryTriple.third_pos (t : EveryTriple U V a b c) (hu : 0 < U) (hw : 0 < U+V)
    (ha : 0 < a) : 0 < c := by
  have hb : 0 < b := by
    exact_mod_cast t.at_real.positive (by exact_mod_cast hu) (by exact_mod_cast hw)
  have h := lt_of_le_of_ne t.norm.nonneg (mul_ne_zero (mul_ne_zero t.ha t.hb) t.hc).symm
  exact pos_of_mul_pos_right h (mul_pos ha hb).le

theorem SplitRow.first (g : SplitRow p N D 1 K U V)
    (hp : p%8 = 3 ∨ p%8 = 5) (hw : 0 < U+V) (hk : 8 ∣ K)
    (old : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 → r ∣ K → ¬IsSquare (-((2:ℚ_[r])*p))) :
    OldCondition p D 1 K U V := by
  let _ : Fact p.Prime := ⟨g.prime⟩
  intro a b c t f h hs
  rw [mul_one] at f
  have sa := g.deep_test t hk f (by rwa [one_mul])
  have hu : 0 < U := by
    rw [g.left]
    exact Nat.cast_pos.mpr (by have := g.sf.ne_zero;have := g.prime.pos;positivity)
  have ha := (strip_pos D a).mp (lt_of_le_of_ne sa.nonneg (strip_ne D t.ha).symm)
  have hc := (strip_pos D c).mpr (t.third_pos hu hw ha)
  refine ⟨sa,On.positive_of_odd_test (g.eliminate_K t (by simp) h sa ?_) hc
    (nonresidue_two hp) hs⟩
  intro r _ h2 e ns
  apply old r h2 e
  apply sq_drop (Nat.cast_ne_zero.mpr g.sf.ne_zero) _
    (g.old_twist (dvd_mul_of_dvd_right e (2*1)))
  rw [g.left] at ns
  push_cast at ns
  convert ns using 1
  ring

#print axioms SplitRow.first
end FourSelmer.Local
