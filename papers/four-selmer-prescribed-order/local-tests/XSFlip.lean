import XSNode

/-! Eliminate the odd primes of the slope after the last slot is known. -/
namespace FourSelmer.Local.SplitRow
variable {p N D L K r : ℕ} {U V a b c : ℚ}
    (g : SplitRow p N D L K U V) (t : EveryTriple U V a b c)
include g t

lemma eliminate_L (co : L.Coprime K) (old : On (2*L) (strip D a))
    (sc : IsSquare (strip D c))
    (bad : ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 → r ∣ L → ¬IsSquare (-((U:ℚ_[r])+V))) :
    On 2 (strip D a) := by
  refine ⟨old.1,fun r hr h₂ => ?_⟩
  let _ : Fact r.Prime := ⟨hr⟩
  by_cases e : r ∣ L
  · have h2 : r ≠ 2 := fun he => h₂ (by rw [he])
    have he : r ∣ 2*L*K := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e 2) _
    have ns := bad r h2 e
    have wn : (U:ℚ_[r])+V ≠ 0 := by rw [←Rat.cast_add];exact Rat.cast_ne_zero.mpr t.hw
    have su := (g.old_iff he c).mp (sq_map sc)
    have hv : ((U:ℚ_[r])+V).valuation = 0 := by
      rw [←Rat.cast_add,Padic.valuation_ratCast]
      have hk := hr.coprime_iff_not_dvd.mp (co.of_dvd_left e)
      exact val_zero g.outer (no_pair hr (no_pair hr h₂ (g.old_out he)) hk)
    by_contra h
    exact ns (node_test (t.at_prime r).ba h2 (by rw [neg_val];exact g.integral_U) hv wn su
      (by rw [Padic.valuation_ratCast];exact odd_strip t.ha hr (g.old_out he) h))
  exact old.2 r hr (no_pair hr h₂ e)

#print axioms eliminate_K
#print axioms eliminate_L
end FourSelmer.Local.SplitRow
