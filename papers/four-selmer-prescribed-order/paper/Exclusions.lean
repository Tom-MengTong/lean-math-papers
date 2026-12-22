import Rows
import OtherRows

/-! All three exclusions in the tuple lemma, with their actual predicates. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

variable {M Y h D : ℕ} {A : Finset (ZMod M)} {l : List ℕ}
    {S : Finset ℕ} {f : ℕ → ℕ}

/-- These are exactly the three tests on a row. Using a square avoids a
rounding convention for the real cutoff sqrt(h). -/
def Retained (p n h : ℕ) (l : List ℕ) : Prop :=
  (modulus l.toFinset).Coprime (p*n) ∧ Spans n l ∧ n.primeFactors.card ^ 2 ≤ h

def rejected (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) (l : List ℕ) : Finset ℕ := by
  classical
  exact S.filter fun p => ¬ Retained p (f p) h l

def discarded (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) (Q : Finset ℕ) :=
  ∑ l ∈ tuples (2*h) Q, ((rejected S f h l).card:ℝ)

theorem rejected_subset (ha : Allowed A) (hl : l ∈ tuples (2*h) (window A h)) :
    rejected S f h l ⊆ (hits S id l ∪ hits S f l ∪ many S f h) ∪ fails S f l := by
  classical
  intro p hp
  obtain ⟨he,hn⟩ := mem_filter.mp hp
  by_cases hp' : p ∈ hits S id l
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hp'))
  by_cases hf : p ∈ hits S f l
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hf))
  by_cases ht : h < (f p).primeFactors.card ^ 2
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,ht⟩))
  have hc := no_hit ha hl he hf
  refine mem_union_right _ (mem_filter.mpr ⟨he,hc,fun hs => hn ⟨?_,hs,le_of_not_gt ht⟩⟩)
  refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
  have hm := List.mem_toFinset.mp hq
  exact Nat.coprime_mul_iff_right.mpr ⟨(no_hit ha hl he hp' q hm).symm,(hc q hm).symm⟩

def otherCost (D r : ℕ) := 4*((r+1).factorial:ℝ)+(1+D)*tailCost (r+2)

theorem rejected_bound (ha : Allowed A) (hl : l ∈ tuples (2*h) (window A h))
    (hh : 1 ≤ h) (H : RowFamily S f M Y) (hp : ∀ p ∈ S, p ∈ Ioc 0 Y)
    (hy : Y ≤ 2^(D*h^2)) (r : ℕ) :
    ((rejected S f h l).card:ℝ) * (h:ℝ)^r ≤ otherCost D r * Y +
      ((fails S f l).card:ℝ) * (h:ℝ)^r := by
  have hf : ∀ p ∈ S, f p ∈ Ioc 0 Y :=
    fun p he => mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (H.sf p he).ne_zero,H.le p he⟩
  have hc := card_le_card (rejected_subset (S:=S) (f:=f) ha hl)
  have hc' : (rejected S f h l).card ≤
      (hits S id l).card+(hits S f l).card+(many S f h).card+(fails S f l).card :=
    hc.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hc'' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (pow_nonneg (Nat.cast_nonneg (α:=ℝ) h) r)
  push_cast at hc''
  have h₁ := hit_saving (f:=id) ha hl hh (Set.injOn_id _) hp r
  have h₂ := hit_saving ha hl hh H.inj hf r
  have h₃ := many_saving H.inj hf hy hh r
  unfold otherCost
  linarith only [hc'',h₁,h₂,h₃]

theorem discarded_negligible [NeZero M] (weighted : WeightedBV)
    (ha : Allowed A) (hne : A.Nonempty) (D r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
      RowFamily S f M Y → (∀ p ∈ S, p ∈ Ioc 0 Y) →
      ((cutoff h)^(2*h))^2 ≤ (Y:ℝ) → Y ≤ 2^(D*h^2) →
      discarded S f h (window A h) * (h:ℝ)^r ≤
        C * Y * count (2*h) (window A h) := by
  obtain ⟨C,hC,H⟩ := span_negligible weighted ha hne D r
  have hp : 0 ≤ otherCost D r := by unfold otherCost tailCost; positivity
  refine ⟨otherCost D r+C,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with h Hh hh
  intro Y S f HF HS hlo hhi
  have hb := sum_le_sum (s:=tuples (2*h) (window A h)) fun l hl =>
    rejected_bound ha hl hh HF HS hhi r
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at hb
  have hs := Hh Y S f HF hlo hhi
  unfold spanLoss count at hs
  unfold discarded count
  linarith only [hb,hs]

#print axioms rejected_subset
#print axioms discarded_negligible
end
end FourSelmer
