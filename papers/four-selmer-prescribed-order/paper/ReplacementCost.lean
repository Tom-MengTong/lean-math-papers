import MovingRatio
import GrowthCost
import HybridBound

/-! Combine the estimates in the order in which absolute values
are taken in the replacement proposition. The test and its retained
rows may depend on the original ordered tuple. -/
open Finset Real
namespace FourSelmer.Replace
noncomputable section
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {n h : ℕ} {Q : Finset ℕ}

def directionCost (h : ℕ) (Y : ℝ) := Y * (exp (2*(h:ℝ)) * exp (-17*(h:ℝ)))

/-- A bound already summed over ordered tuples. Different pieces of a
single frequency can use different choices of moving position. -/
theorem aggregate_saving (H : Statistics h Q) (hh : 2 ≤ h) (hn : n+1 ≤ 2*h)
    (hl : Fintype.card ι ≤ 2*(n+1)) {Y : ℝ} (hy : 0 ≤ Y)
    (S : List ℕ → Finset P) (c : P → ℂ)
    (φ : List ℕ → P → ArrayBits (n+1) ι → ℂ) (x : List ℕ → P → ArrayBits (n+1) ι)
    (hdir : ∀ (i : Fin (n+1)) (a : Bits ι), a ≠ 0 →
      ∑ l ∈ tuples (n+1) Q, ‖direction S c φ x i a l‖ ≤
        count n Q * ((Q.card:ℝ) * directionCost h Y)) :
    ∑ l ∈ tuples (n+1) Q, ‖discrepancy S c φ x l‖ ≤
      count (n+1) Q * (Y * exp (-6*(h:ℝ))) := by
  have hN := (H.tuples _ hn).1
  refine (hybrid_bound S c φ x _ hdir).trans ?_
  let W : ℝ := ((n+1:ℕ):ℝ) * ↑(2^Fintype.card ι - 1:ℕ)
  have hw : 0 ≤ W := by unfold W; positivity
  have hd : 0 ≤ directionCost h Y := by unfold directionCost; positivity
  calc
    _ = W * ((Q.card:ℝ)*count n Q) * directionCost h Y := by unfold W; ring
    _ ≤ W * (exp 2 * (2^n * count (n+1) Q)) * directionCost h Y := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tuple_cost H hn) hw) hd
    _ = (count (n+1) Q * Y) * (W * (exp 2 * 2^n) *
        (exp (2*(h:ℝ)) * exp (-17*(h:ℝ)))) := by unfold directionCost; ring
    _ ≤ _ := by
      rw [← mul_assoc (count _ _) Y]
      exact mul_le_mul_of_nonneg_left (replace_cost hh hn hl) (by positivity)

/-- The moving position is permitted to depend on the step and
direction. directionCost includes exp(2h) for the enumeration of
the auxiliary labels outside the moment estimate. -/
theorem tuple_saving (H : Statistics h Q) (hh : 2 ≤ h) (hn : n+1 ≤ 2*h)
    (hl : Fintype.card ι ≤ 2*(n+1)) {Y : ℝ} (hy : 0 ≤ Y)
    (S : List ℕ → Finset P) (c : P → ℂ)
    (φ : List ℕ → P → ArrayBits (n+1) ι → ℂ) (x : List ℕ → P → ArrayBits (n+1) ι)
    (hmove : ∀ (i : Fin (n+1)) (a : Bits ι), a ≠ 0 →
      ∃ j : Fin (n+1), ∀ l ∈ tuples n Q,
        ∑ q ∈ Q, extendZero Q j (fun z => ‖direction S c φ x i a z‖) l q ≤
          (Q.card:ℝ) * directionCost h Y) :
    ∑ l ∈ tuples (n+1) Q, ‖discrepancy S c φ x l‖ ≤
      count (n+1) Q * (Y * exp (-6*(h:ℝ))) := by
  apply aggregate_saving H hh hn hl hy
  intro i a ha
  obtain ⟨j,hj⟩ := hmove i a ha
  exact moving_bound Q j _ hj

/-- Normalize by the original row count, not by the retained count.
The factor K L covers the possible difference between Y and that count. -/
theorem normalized_bound {T P Y K B L D : ℝ} (ht : 0 < T) (hp : 0 < P)
    (hL : 0 < L) (hu : L ≤ B*(h:ℝ)^2) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hsize : Y ≤ K*L*P) (he : D ≤ T * (Y * exp (-6*(h:ℝ)))) (r : ℕ) :
    D / (T*P) ≤ logCost K B r / L^r := by
  have hd : D / (T*P) ≤ K * L * exp (-6*(h:ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    refine he.trans ?_
    calc
      _ ≤ T * (K*L*P * exp (-6*(h:ℝ))) := by gcongr
      _ = _ := by ring
  exact hd.trans ((le_div_iff₀ (by positivity)).mpr
    (log_absorb (Nat.cast_nonneg _) hL.le hu hk hb r))

#print axioms aggregate_saving
#print axioms tuple_saving
#print axioms normalized_bound
end
end FourSelmer.Replace
