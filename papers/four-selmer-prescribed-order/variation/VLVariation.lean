import VLNorm

/-! Exact finite variation formulation of Section 7. No cardinality
factor in the outcome alphabet and no change of denominator. -/
noncomputable section
open Finset FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
namespace FourSelmer.Chart.Observe

variable {n : ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
  {t : ℕ → ℕ} {l k : ℤ} {P Q : Finset ℕ} {E : ℝ}

def variation (P Q : Finset ℕ) (l k : ℤ) (G : List ℕ → Finset ℕ)
    (D : Data n) (t : ℕ → ℕ) (E : ℝ) : Prop :=
  ∀ c : ℕ → ℂ, (∀ p ∈ P, ‖c p‖ ≤ 1) →
    (∑ m ∈ tuples n Q, sumNorm G D t l k c m) / (count n Q * (P.card:ℝ)) ≤ E

theorem variation_iff :
    variation P Q l k G D t E ↔ comparison P Q l k G D t E := by
  constructor
  · intro h u hu c hc
    exact (div_le_div_of_nonneg_right
      (sum_le_sum fun m _ => upper (m:=m) (G:=G) (D:=D) (t:=t) (c:=c)
        (l:=l) (k:=k) hu)
      (show 0 ≤ count n Q * (P.card:ℝ) by unfold count; positivity)).trans (h c hc)
  · intro h c hc
    have a := h (best G D t l k c) best_ok c hc
    simp only [attained] at a
    exact a

#print axioms variation_iff
end FourSelmer.Chart.Observe
