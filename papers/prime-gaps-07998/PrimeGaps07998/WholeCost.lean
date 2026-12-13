import PrimeGaps07998.JumpTransfer

/-!
# CROSS §1, the whole-column cost

The exact correction from the self-neighbour has positive coefficient.
We take its absolute value only after pairing the two original weights.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset LocalMass Radical

variable {K p : ℕ} {L t : ℝ} {f g : Column}

theorem small_scale (hl : 0 < L) (hp : p ∈ low (cutoff L H)) :
    0 ≤ scale L p ∧ scale L p ≤ 1 := by
  have h := mem_Icc.mp (mem_filter.mp hp).1
  exact ⟨div_nonneg (Real.log_natCast_nonneg _) hl.le,
    ((le_cutoff hl h.1).mp h.2).trans (by norm_num [H])⟩

theorem residualPrime_bound (hL : 100 ≤ L) (hf : Small (cutoff L H) f)
    (hg : Small (cutoff L H) g) : |residualPrime (cutoff L H) L f g| ≤ 72 / L := by
  let K := cutoff L H
  have hl : 0 < L := by linarith
  have hK : Real.log K ≤ L := cutoff_log hl (by norm_num [H]) (by norm_num [H])
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ low K, (2 * charge p) / L := by
      refine sum_le_sum fun p hp => ?_
      have h := base_primes K p hp
      have h1 : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
      have h0 : 0 < (p:ℝ) := by linarith
      have h2 := sub_pos.mpr h1
      obtain ⟨ha,hb⟩ := small_scale hl hp
      have hw : scale L p ^ 2 / p ≤ scale L p / ((p:ℝ)-1) := by
        exact (div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right ha hb)
          h0.le).trans (div_le_div_of_nonneg_left ha h2 (by linarith))
      rw [abs_mul,abs_of_nonneg (show 0 ≤ scale L p ^ 2 / p by positivity)]
      calc
        _ ≤ scale L p / ((p:ℝ)-1) * (2/p) :=
          mul_le_mul hw (charged_bound hL hK hf hg h) (abs_nonneg _) (div_nonneg ha h2.le)
        _ ≤ _ := by
          unfold charge scale
          field_simp
          linarith
    _ ≤ _ := by
      rw [← sum_div,← mul_sum]
      exact div_le_div_of_nonneg_right (by linarith only [charge_sum (base_primes K)]) hl.le

def errQ (L : ℝ) := 16 * Real.exp (-0.089 * L) + 640 / L

/-- All whole prefixes, including ℒ-dependent masks, with no limiting
shape or coprimality restriction on the sampled integer. -/
theorem whole_cost (hL : 100 ≤ L) (ht : 1/2 + H ≤ t) (ht' : t ≤ 1)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |cost (cutoff L t) L (R K L f) (R K L g) - qMain K L t f g| ≤ errQ L := by
  intro K
  have he := edge_cost hL ht ht' hf hg
  dsimp only at he
  rw [exact_main] at he
  refine (abs_sub_le _ (qMain K L t f g + residualPrime K L f g) _).trans ?_
  rw [add_sub_cancel_left]
  refine (add_le_add he (residualPrime_bound hL hf hg)).trans_eq ?_
  rw [errQ,errA]
  ring

theorem at_beta (hL : 100 ≤ L)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |cost (cutoff L β) L (R K L f) (R K L g) - qMain K L β f g| ≤ errQ L :=
  whole_cost hL (by norm_num [β,H]) (by norm_num [β]) hf hg

end PrimeGaps.Pair
