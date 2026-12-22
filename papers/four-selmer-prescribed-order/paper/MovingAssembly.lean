import MovingCell
import ReplacementCost

/-! Moving a prime separately on the pieces indexed by the
pivot set and the auxiliary choices. A piece may disappear on an
entire list of other entries. -/
open Finset Real
namespace FourSelmer.Replace
noncomputable section
variable {n h : ℕ} {Q : Finset ℕ} {B Y : ℝ}

/-- No average estimate is part of this certificate. For each fixed
list a *single* witness cell has to serve all possible completions.
The position can depend on the piece, but not on the list. -/
def Decomposes (Q : Finset ℕ) (n h : ℕ) (B Y : ℝ) (f : List ℕ → ℝ) : Prop :=
  ∃ (I : Type) (s : Finset I) (F : I → List ℕ → ℝ),
    2*(s.card:ℝ) ≤ exp (2*(h:ℝ)) ∧
    (∀ l ∈ tuples (n+1) Q, f l ≤ ∑ i ∈ s, F i l) ∧
    ∀ i ∈ s, ∃ j : Fin (n+1), ∀ l ∈ tuples n Q,
      (∀ q ∈ Q, extendZero Q j (F i) l q ≤ 0) ∨
      ∃ t : Cell, t.Valid Q h B Y ∧ ∀ q ∈ Q, extendZero Q j (F i) l q ≤ t.cost q

theorem pieces_sum (H : Statistics h Q) (hQ : highPrimes h Q) (hh : 100 ≤ h)
    (hB : 0 < B) (hL : 1000000*(h:ℝ)^2 ≤ log B) (hy : 0 ≤ Y)
    {f : List ℕ → ℝ} (hf : Decomposes Q n h B Y f) :
    ∑ l ∈ tuples (n+1) Q, f l ≤ count n Q * ((Q.card:ℝ) * directionCost h Y) := by
  obtain ⟨I,s,F,hs,hf,ht⟩ := hf
  have hc : 0 ≤ count n Q := by unfold count; positivity
  have hp : ∀ i ∈ s, ∑ l ∈ tuples (n+1) Q, F i l ≤
      count n Q * ((Q.card:ℝ) * (2 * (Y * exp (-17*(h:ℝ))))) := by
    intro i hi
    obtain ⟨j,hj⟩ := ht i hi
    apply moving_bound Q j
    intro l hl
    rcases hj l hl with he | ⟨t,hv,hc'⟩
    · exact (sum_nonpos he).trans (by positivity)
    · refine (sum_le_sum hc').trans ?_
      rw [← mul_assoc (Q.card:ℝ) 2, mul_comm (Q.card:ℝ) 2]
      exact Cell.cost_sum H hQ hh hB hL hv
  refine (sum_le_sum hf).trans ?_
  rw [sum_comm]
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul,directionCost]
  calc
    _ = 2*(s.card:ℝ) * (count n Q * ((Q.card:ℝ) * (Y * exp (-17*(h:ℝ))))) := by ring
    _ ≤ exp (2*(h:ℝ)) * (count n Q * ((Q.card:ℝ) * (Y * exp (-17*(h:ℝ))))) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem cell_replacement {P ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Statistics h Q) (hQ : highPrimes h Q) (hh : 100 ≤ h)
    (hB : 0 < B) (hL : 1000000*(h:ℝ)^2 ≤ log B) (hy : 0 ≤ Y)
    (hn : n+1 ≤ 2*h) (hl : Fintype.card ι ≤ 2*(n+1))
    (S : List ℕ → Finset P) (c : P → ℂ)
    (φ : List ℕ → P → ArrayBits (n+1) ι → ℂ) (x : List ℕ → P → ArrayBits (n+1) ι)
    (hf : ∀ i a, a ≠ 0 → Decomposes Q n h B Y (fun l => ‖direction S c φ x i a l‖)) :
    ∑ l ∈ tuples (n+1) Q, ‖discrepancy S c φ x l‖ ≤
      count (n+1) Q * (Y * exp (-6*(h:ℝ))) :=
  aggregate_saving H (by omega) hn hl hy S c φ x
    (fun i a ha => pieces_sum H hQ hh hB hL hy (hf i a ha))

#print axioms pieces_sum
#print axioms cell_replacement
end
end FourSelmer.Replace
