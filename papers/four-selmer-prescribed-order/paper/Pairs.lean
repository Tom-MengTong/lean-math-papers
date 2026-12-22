import Exclusions
import Unordered

/-! Transfer the exact three tests to the uniform measure on distinct
twisting products. All changes of measure are finite equalities. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

variable {M h Y Z : ℕ} {S Q : Finset ℕ} {f : ℕ → ℕ}

def rejectedPairs (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) (Q : Finset ℕ) :=
  (twists (2*h) Q).sigma fun d => rejected S f h d.primeFactors.toList

theorem rejected_congr {l l' : List ℕ} (hl : l.toFinset = l'.toFinset) :
    rejected S f h l = rejected S f h l' := by
  classical
  have hm (q : ℕ) : q ∈ l ↔ q ∈ l' := by
    rw [← List.mem_toFinset,hl,List.mem_toFinset]
  have hs (n : ℕ) : selected n l = selected n l' := by
    ext x
    simp only [selected,Set.mem_ofPred_eq,hm]
  unfold rejected
  refine filter_congr fun p _ => ?_
  simp only [Retained,Spans,hl,hs]

theorem discarded_pairs (hq : Pool Z Q) :
    discarded S f h Q = ((2*h).factorial:ℝ)*((rejectedPairs S f h Q).card:ℝ) := by
  let w := fun d : ℕ => ((rejected S f h d.primeFactors.toList).card:ℝ)
  calc
    _ = ∑ l ∈ tuples (2*h) Q, w (twist l) := by
      refine sum_congr rfl fun l hl => ?_
      have he : (twist l).primeFactors.toList.toFinset = l.toFinset := by
        rw [toList_toFinset,primeFactors_twist hq hl]
      unfold w
      rw [rejected_congr he]
    _ = _ := by
      rw [twist_sum hq,rejectedPairs,card_sigma,Nat.cast_sum]

theorem pair_bound [NeZero M] (weighted : WeightedBV)
    {A : Finset (ZMod M)} (ha : Allowed A) (hne : A.Nonempty) (D r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
      RowFamily S f M Y → (∀ p ∈ S, p ∈ Ioc 0 Y) →
      ((cutoff h)^(2*h))^2 ≤ (Y:ℝ) → Y ≤ 2^(D*h^2) →
      ((rejectedPairs S f h (window A h)).card:ℝ) * (h:ℝ)^r ≤
        C * Y * (twists (2*h) (window A h)).card := by
  obtain ⟨C,hC,H⟩ := discarded_negligible weighted ha hne D r
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with h Hh
  intro Y S f HF HS hlo hhi
  have hs := Hh Y S f HF HS hlo hhi
  rw [discarded_pairs (ha.pool h),twist_card (ha.pool h)] at hs
  have hp : 0 < ((2*h).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs]

#print axioms discarded_pairs
#print axioms pair_bound
end
end FourSelmer
