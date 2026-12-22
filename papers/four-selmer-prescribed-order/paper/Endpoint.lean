import Pairs
import Heights

/-! The exclusion estimate from the manuscript with a real parameter X
and uniform measure on distinct products. The only analytic assumption
besides the stated row-size conditions is WeightedBV. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

private theorem normalize_loss {R h C Y N T L B K : ℝ} {r : ℕ}
    (hr : 0 ≤ R) (hh : 0 < h) (hc : 0 ≤ C) (hn : 0 ≤ N) (ht : 0 ≤ T)
    (hl : 0 ≤ L) (hk : 0 < K) (hb : 0 < B)
    (hL : L ≤ B*h^2) (hd : Y ≤ K * L * N)
    (h₀ : R*h^(2*(r+1)) ≤ C*Y*T) :
    R*L^r ≤ C*K*B^(r+1)*N*T := by
  have hd' := hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL hk.le) hn)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' hc) ht)
  apply le_of_mul_le_mul_right _ (pow_pos hh 2)
  calc
    _ ≤ R*(B*h^2)^r*h^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hL r) hr) (sq_nonneg _)
    _ = R*h^(2*(r+1))*B^r := by ring
    _ ≤ C*(K*(B*h^2)*N)*T*B^r := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hb.le _)
    _ = _ := by ring

/-- A fixed parameter K pays for the reciprocal row density. The pointwise
assumptions on Y allow a common integral upper cutoff for both p and N_p.
The output constant is independent of Y, the row set and the affine offset. -/
theorem paper_exclusions (weighted : WeightedBV) {M : ℕ} [NeZero M]
    (d : 8 ∣ M) (B : Finset ℕ) {κ K : ℝ}
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hK : 0 < K) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      0 < (twists (2*h) Q).card ∧
      ∀ (Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
        RowFamily S f M Y → (∀ p ∈ S, p ∈ Ioc 0 Y) →
        X ≤ Y → (Y:ℝ) ≤ X^2 → (Y:ℝ) ≤ K*log X*S.card →
        ((rejectedPairs S f h Q).card:ℝ) * (log X)^r ≤
          C * S.card * (twists (2*h) Q).card := by
  obtain ⟨c,hc,H⟩ := pair_bound weighted (classes_allowed d B) ⟨_,class_one d B⟩
    (ceilingExponent κ) (2*(r+1))
  refine ⟨c*K*(4/κ)^(r+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),(height_tends hk).eventually H,
    (height_tends hk).eventually (paper_statistics d B),
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ))] with X hx Hx Hq hh
  let h := height κ X
  let Q := window (classes M B) h
  have hm : 0 < count (2*h) Q := (Hq.tuples (2*h) le_rfl).1
  rw [twist_card Hq.pool] at hm
  constructor
  · by_contra! he
    have hz : (twists (2*h) Q).card = 0 := Nat.eq_zero_of_le_zero he
    rw [hz,Nat.cast_zero,mul_zero] at hm
    exact lt_irrefl _ hm
  intro Y S f HR HS hlo hhi hd
  have hR := fits_range hk hu hx hh hlo hhi
  exact normalize_loss (Nat.cast_nonneg _) (Nat.cast_pos.mpr hh) hc.le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (log_nonneg hx) hK (by positivity)
    (height_bounds hk hx hh).2 hd (Hx Y S f HR HS hR.1 hR.2)

#print axioms paper_exclusions
end
end FourSelmer
