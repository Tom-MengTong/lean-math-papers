import PrimeGaps07998.Window

/-! Only the width of a prime-power interval enters the diagonal term.
The missing source length has an exact positive part at the upper cutoff. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical
open scoped ArithmeticFunction

def lost (l r z : ℝ) := (r-l) - span l (min r (β-z))

variable {p K : ℕ} {l r z L : ℝ} {f g : Column}

theorem lost_le (l r z : ℝ) : lost l r z ≤ r-l :=
  sub_le_self _ (le_max_right _ _)

theorem lost_nonneg (hlr : l ≤ r) (z : ℝ) : 0 ≤ lost l r z :=
  sub_nonneg.mpr (max_le (by linarith only [min_le_left r (β-z)]) (sub_nonneg.mpr hlr))

theorem lost_zero (hlr : l ≤ r) (hz : z ≤ β-r) : lost l r z = 0 := by
  rw [lost,span,min_eq_left (by linarith : r ≤ β-z),max_eq_left (sub_nonneg.mpr hlr),sub_self]

theorem lost_all (hz : β-l ≤ z) (r : ℝ) : lost l r z = r-l := by
  have h : min r (β-z) ≤ l := (min_le_right _ _).trans (by linarith)
  rw [lost,span,max_eq_right (sub_nonpos.mpr h),sub_zero]

theorem jump_diag (hp : p.Prime) (K : ℕ) (L : ℝ) (f g : Column) :
    diag K L (jump K p f) (jump K p g) = p * charged K L f g p := by
  have h := congrArg₂ (· - ·) (jump_sum hp K L 1 f g) (jump_sum hp K L 0 f g)
  rw [main_eq,main_eq,← sum_sub_distrib] at h
  calc
    _ = _ := by
      rw [← show (∑ n ∈ ids K with p ∣ n, (mass L n *
          ((p:ℝ) * row K L 1 f g n + scale L p * f n * g n) -
          mass L n * ((p:ℝ) * row K L 0 f g n + scale L p * f n * g n))) =
          p * charged K L f g p from ?_]
      linarith only [h]
      rw [charged,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold row; ring

theorem jump_total (K : ℕ) (L : ℝ) (f g : Column) :
    (∑ p ∈ low K, linkWeight L p * diag K L (jump K p f) (jump K p g)) =
      logDiag K L f g / L := by
  rw [← log_charged,sum_div]
  refine sum_congr rfl fun p hp => ?_
  have h := base_primes _ _ hp
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast h.ne_zero
  rw [jump_diag h,linkWeight,ArithmeticFunction.vonMangoldt_apply_prime h]
  field_simp

def tilted (K : ℕ) (L : ℝ) (f g : Column) :=
  ∑ k ∈ ids K, mass L k * tilt L k * f k * g k

theorem tilted_eq (K : ℕ) (L : ℝ) (f g : Column) :
    tilted K L f g = (1-β)*diag K L f g + logDiag K L f g/L := by
  rw [tilted,diag,logDiag,mul_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold tilt scale; ring

end PrimeGaps.Pair
