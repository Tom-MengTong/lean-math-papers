import PrimeGaps07998.OrderedShell

/-! Separate the two actual coefficients. Retain the strict ordering and both original product thresholds as comparisons between columns. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

open scoped Classical
open Masks

def frontWeight (L : ℝ) (l r : ℕ) :=
  if Clean L l r ∧ r / r.minFac ≤ smallCap L then tagWeight L r else 0
def backWeight (L : ℝ) (l s : ℕ) :=
  if Clean L l s then tagWeight L s else 0

def ordered (L : ℝ) (l : ℕ) (K : ℕ → ℕ → ℝ) (r s : ℕ) :=
  if maxPrime s < capPrime (smallCap L) r then gate (ground L) (ceiling L) (r*(s*l)) * K r s
  else 0

theorem point_mask (L : ℝ) (l r s : ℕ) (K : ℕ → ℕ → ℝ) :
    (if Active L l r s then tagWeight L r * tagWeight L s * K r s else 0) =
    frontWeight L l r * backWeight L l s * ordered L l K r s := by
  by_cases hr : Clean L l r
  · by_cases hs : Clean L l s
    · by_cases hu : r / r.minFac ≤ smallCap L
      · by_cases ho : maxPrime s < capPrime (smallCap L) r
        · simp [Active,hr,hs,First,hu,ho,frontWeight,backWeight,ordered,gate,← mul_assoc]
        simp [Active,First,ordered,ho]
      simp [Active,First,frontWeight,hu]
    simp [Active,backWeight,hs]
  simp [Active,frontWeight,hr]

theorem to_mask (hL : 0 < L) (hl : 0 < l) (y z : ℝ) :
    (∑ q ∈ valid L l, tagWeight L q * entry (cutoff L β) (top L β y) y z q) =
      pair (Icc 1 (axis L)) (Icc 1 (axis L)) (ordered L l (form L β y z))
        (frontWeight L l) (backWeight L l) := by
  rw [active_eq hL hl,indices,sum_filter,sum_product,pair]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
    point_mask L l r s (form L β y z)

variable {R S : Finset ℕ} {K : ℕ → ℕ → ℝ} {E : ℝ}
theorem mask_bound (g : Bound R S K E) (hk : R.card < 2^bits L) (hr : ∀ r ∈ R, 0 < r)
    (l : ℕ) : Bound R S (ordered L l K)
      ((bits L:ℝ)*(bits L*E+bits L*E)) := by
  have h₁ := gate_bound g hk (fun r => r) (fun s => s*l) hr (ground L) (ceiling L)
  refine (h₁.compare hk (fun r => -(capPrime (smallCap L) r:ℝ))
    (fun s => -(maxPrime s:ℝ))).congr ?_
  intro r _ s _
  simp only [Masks.mask,neg_lt_neg_iff,Nat.cast_lt,ordered]

end PrimeGaps.HB
