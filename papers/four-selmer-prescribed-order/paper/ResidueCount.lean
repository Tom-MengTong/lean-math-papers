import ResidueMass
import Thinning

/-! A uniform finite form of the final partial-period estimate. -/

open Finset
namespace FourSelmer
noncomputable section

def admissibleOffsets (P : Finset ℕ) (a T : ℕ) :=
  (range T).filter fun k => ∀ q ∈ P, jacobiSym ((a+k : ℕ) : ℤ) q = 1

variable {Z d : ℕ} {P : Finset ℕ}

private theorem majorant_lower (P : Finset ℕ) (a T : ℕ) :
    ((admissibleOffsets P a T).card : ℝ) * 2^P.card ≤
    ∑ k ∈ range T, majorant P (a+k) := by
  calc
    _ = ∑ _ ∈ admissibleOffsets P a T, (2 : ℝ)^P.card := by simp
    _ = ∑ k ∈ admissibleOffsets P a T, majorant P (a+k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [← prod_const]
      apply prod_congr rfl
      intro q hq
      simp only [J,(mem_filter.mp hk).2 q hq,Int.cast_one]
      norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
      majorant_nonneg _ _

theorem complete_period_count (hp : Pool Z P) (hd : modulus P ∣ d) (a : ℕ) :
    ((admissibleOffsets P a d).card : ℝ) ≤ (d:ℝ) * (1/2:ℝ)^P.card := by
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ)<2^P.card)]
  exact (majorant_lower P a d).trans_eq (majorant_full hp hd a)

theorem partial_period_count (hp : Pool Z P) (hd : modulus P ∣ d) (hd' : 0 < d) (a T : ℕ) :
    ((admissibleOffsets P a T).card : ℝ) ≤ ((T:ℝ)+d) * (1/2:ℝ)^P.card := by
  let u := d * (T/d+1)
  have h1 : T ≤ u := by
    unfold u
    rw [Nat.mul_succ]
    have := Nat.mod_add_div T d
    have := Nat.mod_lt T hd'
    omega
  have h2 : u ≤ T + d := by
    unfold u
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hsub : admissibleOffsets P a T ⊆ admissibleOffsets P a u :=
    fun _ h => mem_filter.mpr ⟨range_mono h1 (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  calc
    _ ≤ ((admissibleOffsets P a u).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ _ := (complete_period_count hp (hd.trans (dvd_mul_right _ _)) a).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))

/-- Every negative coordinate of g must have positive symbol on u.
This applies to intervals with different starting points for different tuples. -/
theorem average_offsets {Q : Finset ℕ} (hq : Pool Z Q) (i : ℕ) (S : Finset ℕ)
    (a : List ℕ → ℕ) (T : ℕ) (B : ℝ) (hb : ∀ l ∈ tuples i Q,
      (modulus l.toFinset : ℝ) ≤ B) :
    (∑ l ∈ tuples i Q, ((admissibleOffsets (S ∩ l.toFinset) (a l) T).card : ℝ)) ≤
      ((T:ℝ)+B) * weightedCount i Q S := by
  unfold weightedCount
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  have h : Pool Z l.toFinset := hq.restrict
    (fun q h => ((mem_tuples i Q l).mp hl).2.1 q (List.mem_toFinset.mp h))
  have hs : S ∩ l.toFinset ⊆ l.toFinset := inter_subset_right
  have hd : modulus (S ∩ l.toFinset) ∣ modulus l.toFinset :=
    prod_dvd_prod_of_subset _ _ id hs
  exact (partial_period_count (h.restrict hs) hd h.pos (a l) T).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (hb l hl) _) (by positivity))

#print axioms complete_period_count
#print axioms partial_period_count
#print axioms average_offsets
end
end FourSelmer
