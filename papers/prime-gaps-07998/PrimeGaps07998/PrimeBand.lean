import PrimeGaps07998.MovingInput

/-! Two-sided first-prime mass on half-open intervals, including a
possibly empty interval and all endpoints of the original grid. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical LocalMass

variable {L x y : ℝ} {K : ℕ} {S : Finset ℕ}

def primesIn (L x y : ℝ) := low (cutoff L y) \ low (cutoff L x)

theorem mem_primesIn (hl : 0 < L) {p : ℕ} :
    p ∈ primesIn L x y ↔ p.Prime ∧ x < scale L p ∧ scale L p ≤ y := by
  by_cases hp : p.Prime
  · simp only [primesIn,mem_sdiff,low,base,mem_filter,mem_Icc,hp,hp.one_le,
      le_cutoff hl hp.pos,true_and,not_le,and_comm]
  · simp [primesIn,low,base,hp]

theorem prime_band (hl : 0 < L) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |(∑ p ∈ primesIn L x y, primeWeight L p) - (y-x)| ≤ 80/L := by
  have hs : low (cutoff L x) ⊆ low (cutoff L y) :=
    filter_subset_filter _ (Icc_subset_Icc_right (cutoff_mono hl.le hxy))
  rw [primesIn,sum_sdiff_eq_sub hs,show (80:ℝ)/L = 42/L + 38/L by ring]
  have h1 := prime_prefix hl hx
  have h2 := prime_prefix hl (hx.trans hxy)
  exact abs_le.mpr ⟨by linarith only [h1.2,h2.1],by linarith only [h1.1,h2.2]⟩

theorem prime_interval (hl : 0 < L) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hp : AllPrime S) (hi : ∀ p ∈ S, x < scale L p ∧ scale L p ≤ y) :
    ∑ p ∈ S, primeWeight L p ≤ y-x + 80/L := by
  have hs : S ⊆ primesIn L x y := fun p h => (mem_primesIn hl).mpr ⟨hp p h,hi p h⟩
  refine (sum_le_sum_of_subset_of_nonneg hs fun p h _ =>
    prime_nonneg hl.le ((mem_primesIn hl).mp h).1).trans ?_
  exact sub_le_iff_le_add'.mp (abs_le.mp (prime_band hl hx hxy)).2

theorem prime_clip (hl : 0 < L) (hx : 0 ≤ x) (hp : AllPrime S)
    (hi : ∀ p ∈ S, x < scale L p ∧ scale L p ≤ y) :
    ∑ p ∈ S, primeWeight L p ≤ max (y-x) 0 + 80/L := by
  by_cases hxy : x ≤ y
  · rw [max_eq_left (sub_nonneg.mpr hxy)]
    exact prime_interval hl hx hxy hp hi
  have he : S = ∅ := eq_empty_of_forall_notMem fun p h =>
    hxy ((hi _ h).1.le.trans (hi _ h).2)
  rw [he,sum_empty,max_eq_right (sub_nonpos.mpr (le_of_not_ge hxy)),zero_add]
  positivity

end PrimeGaps.Pair
