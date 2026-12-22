import NROrigin

/-! Quantitative change of ordering for Smith's path law. No error
estimate on the integer-ordered sample is assumed here. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

/-- Theorem 2.14 at each tuple, plus Theorem 1.5 at the all-zero path. -/
structure Inputs (B : ℕ) (b : Parity) (g : ℤ → Path) (c : ℝ) : Prop where
  localLaw : Conditional B b (g ∘ value) c
  zeroPath : Qualitative g

variable {B : ℕ} {b : Parity} {g : ℤ → Path} {c : ℝ}

theorem identify_ratio (L : Level B) (d : ∀ k, k ≠ 0 → Antitone (g k))
    (w : TwistInvariant g) (hc : 0 < c) (s : Inputs B b g c) :
    ratio B b = 1/2 :=
  Walk.half (both L d w s.localLaw hc false) (half_pos (half_pos hc)) (cutoff s.zeroPath)

/-- Proposition 10.1. The bound holds for every set of paths
after merging the classes and changing heights, with either convention. -/
theorem path_law (L : Level B) (d : ∀ k, k ≠ 0 → Antitone (g k))
    (w : TwistInvariant g) (hc : 0 < c) (s : Inputs B b g c)
    (sf : Bool) :
    Near (sample (points sf) g) markov (loss B+2) (c/2/2) :=
  unmix (identify_ratio L d w hc s) (both L d w s.localLaw hc sf)

def ranks (sf : Bool) (g : ℤ → Path) := project (sample (points sf) g)

theorem first_two (L : Level B) (d : ∀ k, k ≠ 0 → Antitone (g k))
    (w : TwistInvariant g) (hc : 0 < c) (s : Inputs B b g c)
    (sf : Bool) :
    Approx (ranks sf g) (loss B+2) (c/2/2) :=
  project_close (path_law L d w hc s sf)

theorem orders (L : Level B) (d : ∀ k, k ≠ 0 → Antitone (g k))
    (w : TwistInvariant g) (hc : 0 < c) (s : Inputs B b g c)
    (sf : Bool) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, allowed (c/2/2) H m →
      OrderLaw (ranks sf g H) m ((loss B+2)*speed (c/2/2) H) ∧
      |Natural.conditional (ranks sf g H) m {m} / predict m {m}-1| ≤
        512*(loss B+2)*speed (c/2/2/2) H := by
  exact growing (half_pos (half_pos hc)) (add_nonneg (loss_pos B).le (by norm_num))
    (first_two L d w hc s sf)

#print axioms identify_ratio
#print axioms path_law
#print axioms first_two
#print axioms orders
end FourSelmer.Change
