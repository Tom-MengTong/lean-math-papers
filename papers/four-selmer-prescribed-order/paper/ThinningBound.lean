import Thinning
import PaperScale

/-! Average of the exact penalty 2^{-k}. No independence assertion about prime tuples. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

private theorem loss_le_one (h i : ℕ) (hi : i ≤ 2*h) : paperLoss h i ≤ 1 := by
  unfold paperLoss tolerance
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  have h' : (i : ℝ) ≤ 2*h := by exact_mod_cast hi
  have hh : 2*(i : ℝ) ≤ exp (5*h) := by
    linarith [add_one_le_exp (5*h : ℝ),Nat.cast_nonneg (α:=ℝ) h]
  have hx := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(i:ℝ)) hh 2
  rw [← exp_nat_mul] at hx
  norm_num [mul_pow, show (2:ℝ) * (5*h) = 10*h by ring] at hx
  exact hx

/-- A uniform bound for all retained sets of size at most nine tenths.
Small sets can be extended inside the original pool. -/
theorem retained_bound : ∀ᶠ h : ℕ in atTop, ∀ i ≤ 2*h, ∀ Q : Finset ℕ,
    Pool ⌊cutoff h⌋₊ Q → 10 * (4^i * threshold h) ≤ 9*Q.card →
    ∀ T ⊆ Q, 10*T.card ≤ 9*Q.card →
      count i T ≤ (exp 2 * (9/10 : ℝ)^i) * count i Q := by
  filter_upwards [manuscript_clique] with h HC
  intro i hi Q hq hs T ht ht'
  obtain ⟨U,htu,hu,hcard⟩ := exists_subsuperset_card_eq
    (n := 9*Q.card/10) ht (by omega) (by omega)
  have hp : Pool ⌊cutoff h⌋₊ U := fun q hmem => hq q (hu hmem)
  have hlo := (HC i hi Q hq (by omega)).1
  have hhi := (HC i hi U hp (by omega)).2
  have hx : (U.card : ℝ) ≤ 9/10 * Q.card := by
    have hnat : 10 * (U.card : ℝ) ≤ 9*Q.card := by
      exact_mod_cast (show 10*U.card ≤ 9*Q.card by omega)
    linarith
  have hm := model_mono i (Nat.cast_nonneg _) hx
  rw [model_scale] at hm
  have hd : model i Q.card ≤ exp (paperLoss h i) * count i Q := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hlo
    exact hlo
  calc
    _ ≤ count i U := count_mono i htu
    _ ≤ _ := hhi
    _ ≤ exp (paperLoss h i) * ((9/10 : ℝ)^i * (exp (paperLoss h i) * count i Q)) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
        (exp_pos _).le
    _ = (exp (paperLoss h i + paperLoss h i) * (9/10 : ℝ)^i) * count i Q := by
      rw [exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith only [loss_le_one h i hi])) (by positivity)) (count_nonneg _ _)

/-- Chebyshev and the exact subset count. The error term uses the fraction
of deleted subsets and is not multiplied by a count of ordered tuples twice. -/
theorem average_penalty {i : ℕ} {Q S : Finset ℕ} {α : ℝ}
    (hs : S ⊆ Q) (hn : Q.card ≤ 4*S.card) (hp : 0 < Q.card) (ha : 0 ≤ α)
    (hretain : ∀ T ⊆ Q, 10*T.card ≤ 9*Q.card → count i T ≤ α * count i Q) :
    weightedCount i Q S ≤ (α + 400 / (Q.card : ℝ)) * count i Q := by
  have hc : 0 < (Q.card : ℝ) := by exact_mod_cast hp
  have hlight : ((light Q.card S).card : ℝ) ≤ 2^S.card * (400 / (Q.card : ℝ)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hc 2)
    refine (light_count hs hn).trans (le_of_eq ?_)
    field_simp
  have hpoint (R : Finset ℕ) (hR : R ∈ S.powerset) :
      count i (Q \ R) ≤ α * count i Q + if 10*R.card < Q.card then count i Q else 0 := by
    split_ifs with h
    · exact (count_mono i sdiff_subset).trans (le_add_of_nonneg_left
        (mul_nonneg ha (count_nonneg _ _)))
    · rw [add_zero]
      have hsmall := card_sdiff_add_card_eq_card (Subset.trans (mem_powerset.mp hR) hs)
      exact hretain _ sdiff_subset (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^S.card)
  rw [← thinning_identity]
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib,sum_const,card_powerset,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  push_cast
  change (2 : ℝ)^S.card * (α * count i Q) +
    ((light Q.card S).card : ℝ) * count i Q ≤ _
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hlight
    (count_nonneg i Q))) ?_
  exact le_of_eq (by ring)

/-- A deterministic version of the random-retention argument in §6,
uniform in the integer g. -/
theorem manuscript_penalty : ∀ᶠ h : ℕ in atTop, ∀ i ≤ 2*h, ∀ Q : Finset ℕ,
    Pool ⌊cutoff h⌋₊ Q → 10 * (4^i * threshold h) ≤ 9*Q.card → 0 < Q.card →
    ∀ g : ℕ, Q.card ≤ 4 * (negative Q g).card →
      weightedCount i Q (negative Q g) ≤
      (exp 2 * (9/10 : ℝ)^i + 400 / (Q.card : ℝ)) * count i Q := by
  filter_upwards [retained_bound] with h H
  intro i hi Q hq hs hp g hn
  exact average_penalty (filter_subset _ _) hn hp (by positivity) (H i hi Q hq hs)

#print axioms retained_bound
#print axioms average_penalty
#print axioms manuscript_penalty
end
end FourSelmer
