import XSBack

/-! The middle slot and the node obstruction work in both directions.
The test for a first or last valuation bit uses the *middle* bit, so the
unpaired loss is seen at exactly -U or -(U+V), at arbitrary depth. -/
namespace FourSelmer.Local
variable {p N D L K r : ℕ} {U V a b c : ℚ}

lemma odd_strip {x : ℚ} (h : x ≠ 0) (hr : r.Prime) (hd : ¬r ∣ D)
    (u : padicValRat r (strip D x) % 2 ≠ 0) : padicValRat r x % 2 = 1 := by
  rw [strip_outside h hr hd] at u
  omega

lemma node_test [Fact r.Prime] {x y z u v : ℚ_[r]}
    (h : Feasible u v x y z) (hr : r ≠ 2) (hu : 0 ≤ u.valuation)
    (hv : v.valuation = 0) (hn : v ≠ 0) (hs : IsSquare z) (odd : y.valuation % 2 = 1) :
    IsSquare (-v) := by
  have hy := even_square hs
  have t := h.total
  exact sq_drop h.hc (by rw [mul_comm]; exact h.node hr hu hv hn (by omega)) hs

namespace BaseRow
variable (g : BaseRow p N D L K U V) [Fact r.Prime]
include g

lemma integral_U : 0 ≤ (U:ℚ_[r]).valuation := by
  rw [Padic.valuation_ratCast,Family.val_sign r (.inl g.left)]
  exact Int.natCast_nonneg _

lemma integral_W : 0 ≤ (-((U:ℚ_[r])+V)).valuation := by
  rw [neg_val,←Rat.cast_add,Padic.valuation_ratCast,Family.val_sign r g.outer]
  exact Int.natCast_nonneg _

end BaseRow

namespace SplitRow
variable (g : SplitRow p N D L K U V) (t : EveryTriple U V a b c)
include g t

lemma eliminate_K (co : L.Coprime K) (old : On (2*K) (strip D c)) (sa : IsSquare (strip D a))
    (bad : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 → r ∣ K → ¬IsSquare (-(U:ℚ_[r]))) :
    On 2 (strip D c) := by
  refine ⟨old.1,fun r hr h₂ => ?_⟩
  let _ : Fact r.Prime := ⟨hr⟩
  by_cases e : r ∣ K
  · have h2 : r ≠ 2 := fun he => h₂ (by rw [he])
    have he : r ∣ 2*L*K := dvd_mul_of_dvd_right e _
    have ns := bad r h2 e
    have un : (U:ℚ_[r]) ≠ 0 := Rat.cast_ne_zero.mpr t.hu
    have su := (g.old_iff he a).mp (sq_map sa)
    have hv : (U:ℚ_[r]).valuation = 0 := by
      rw [Padic.valuation_ratCast]
      have k := g.old_out he
      have hL := hr.coprime_iff_not_dvd.mp (co.symm.of_dvd_left e)
      have hP : ¬ r ∣ p := fun w =>
        g.noP ((Nat.prime_dvd_prime_iff_eq hr g.prime).mp w ▸ dvd_mul_of_dvd_right e L)
      exact val_zero (.inl g.left) (no_pair hr (no_pair hr (no_pair hr h₂ k) hL) hP)
    by_contra h
    exact ns (node_test (t.at_prime r).bc h2 g.integral_W hv un su
      (by rw [Padic.valuation_ratCast];exact odd_strip t.hc hr (g.old_out he) h))
  exact old.2 r hr (no_pair hr h₂ e)

end SplitRow
end FourSelmer.Local
