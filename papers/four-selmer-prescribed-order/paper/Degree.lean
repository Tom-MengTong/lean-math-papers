import PoolBounds
import Cliques

/-! A deterministic recurrence step for the ordered tuple count. -/

open Finset
namespace FourSelmer
noncomputable section

theorem count_nonneg (i : ℕ) (Q : Finset ℕ) : 0 ≤ count i Q := Nat.cast_nonneg _

variable {δ b k L U : ℝ} {i : ℕ} {Q : Finset ℕ}

/-- For each good prime, the next set still meets the cardinality threshold. -/
theorem good_degree {q : ℕ} (hq : q ∈ Q \ bad Q δ)
    (hd : δ ≤ 1/2) (hk : 4 * k ≤ (Q.card : ℝ)) :
    k ≤ ((neighbors Q q).card : ℝ) ∧
    (1-δ)*(Q.card/2 : ℝ) ≤ (neighbors Q q).card ∧
    ((neighbors Q q).card : ℝ) ≤ (1+δ)*(Q.card/2 : ℝ) := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
  have h : |2 * ((neighbors Q q).card : ℝ) - Q.card| ≤ δ * Q.card :=
    le_of_not_gt fun l => hn (mem_filter.mpr ⟨hm,l⟩)
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have h3 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) Q.card)
  constructor
  · linarith
  constructor <;> linarith

/-- The upper estimate uses monotonicity on bad vertices. The lower estimate
discards them. No independence of different neighborhoods is assumed. -/
theorem count_step
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hl : 0 ≤ L) (hu : 0 ≤ U)
    (_hk : 0 ≤ k) (hs : 4*k ≤ (Q.card : ℝ))
    (hb : ((bad Q δ).card : ℝ) ≤ b * Q.card)
    (ih : ∀ S ⊆ Q, k ≤ (S.card : ℝ) →
      L * model i S.card ≤ count i S ∧ count i S ≤ U * model i S.card) :
    ((1-b)*(1-δ)^i*L) * model (i+1) Q.card ≤ count (i+1) Q ∧
    count (i+1) Q ≤ (((1+δ)^i + b*2^i)*U) * model (i+1) Q.card := by
  let G := Q \ bad Q δ
  let F := fun q => count i (neighbors Q q)
  let s : ℝ := Q.card
  let M := model i (s/2)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hm : 0 ≤ M := model_nonneg _ (by positivity)
  have hgood (q : ℕ) (hq : q ∈ G) :
      L * ((1-δ)^i*M) ≤ F q ∧ F q ≤ U * ((1+δ)^i*M) := by
    obtain ⟨hsize,hlo,hhi⟩ := good_degree hq hd' hs
    obtain ⟨a,c⟩ := ih (neighbors Q q) (filter_subset _ _) hsize
    dsimp only [M]
    rw [← model_scale, ← model_scale]
    exact ⟨(mul_le_mul_of_nonneg_left (model_mono _ (mul_nonneg (by linarith)
      (by positivity)) hlo) hl).trans a,
      c.trans (mul_le_mul_of_nonneg_left (model_mono _ (Nat.cast_nonneg _) hhi) hu)⟩
  have hsub : bad Q δ ⊆ Q := filter_subset _ _
  have hgs : (1-b)*s ≤ (G.card : ℝ) := by
    have he : (G.card : ℝ) + (bad Q δ).card = s := by
      dsimp only [s,G]
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    change ((bad Q δ).card : ℝ) ≤ b * s at hb
    linarith
  have hgs' : (G.card : ℝ) ≤ s := Nat.cast_le.mpr (card_le_card sdiff_subset)
  rw [count_succ, model_succ]
  constructor
  · calc
      _ = (1-b)*s * (L*((1-δ)^i*M)) := by dsimp only [s,M]; ring
      _ ≤ (G.card : ℝ) * (L*((1-δ)^i*M)) :=
        mul_le_mul_of_nonneg_right hgs (by have := sub_nonneg.mpr (show δ ≤ 1 by linarith); positivity)
      _ = ∑ _q ∈ G, L*((1-δ)^i*M) := by simp
      _ ≤ ∑ q ∈ G, F q := sum_le_sum fun q hq => (hgood q hq).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q _ _ => count_nonneg _ _)
  · have hbad (q : ℕ) : F q ≤ U*(2^i*M) := by
      have htop := (ih Q (Subset.refl Q) (by linarith)).2
      have he : 2^i*M = model i s := by
        dsimp only [M]
        rw [← model_scale, show 2 * (s/2) = s by ring]
      rw [he]
      exact (count_mono i (filter_subset _ _)).trans htop
    calc
      _ = (∑ q ∈ G, F q) + ∑ q ∈ bad Q δ, F q := (sum_sdiff hsub).symm
      _ ≤ (∑ _q ∈ G, U*((1+δ)^i*M)) + ∑ _q ∈ bad Q δ, U*(2^i*M) :=
        add_le_add (sum_le_sum fun q hq => (hgood q hq).2) (sum_le_sum fun q _ => hbad q)
      _ = (G.card : ℝ) * (U*((1+δ)^i*M)) + (bad Q δ).card * (U*(2^i*M)) := by simp
      _ ≤ s * (U*((1+δ)^i*M)) + b*s * (U*(2^i*M)) :=
        add_le_add (mul_le_mul_of_nonneg_right hgs' (by positivity))
          (mul_le_mul_of_nonneg_right hb (by positivity))
      _ = _ := by dsimp only [s,M]; ring

#print axioms count_step
end
end FourSelmer
