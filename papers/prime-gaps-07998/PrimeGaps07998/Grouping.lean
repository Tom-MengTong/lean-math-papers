import PrimeGaps07998.Quadratic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The first-crossing argument with a distinguished small slot

The indices are arbitrary, so repeated factors of equal length retain
their multiplicity. The seed can be empty, or a singleton cut from q.
-/
noncomputable section
namespace PrimeGaps.Grouping
open Finset

variable {ι : Type*} [DecidableEq ι]
variable {I : Finset ι} {w : ι → ℝ} {l u : ℝ}

def Split (I : Finset ι) (w : ι → ℝ) (l u : ℝ) : Prop :=
  ∃ S ⊆ I, l ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i ≤ u

def small (I : Finset ι) (w : ι → ℝ) (l : ℝ) : Finset ι :=
  I.filter (fun i => w i < l)

omit [DecidableEq ι] in
theorem avoid (h : ¬ Split I w l u) {S : Finset ι} (hs : S ⊆ I)
    (hu : ∑ i ∈ S, w i ≤ u) : ∑ i ∈ S, w i < l :=
  lt_of_not_ge fun he => h ⟨S,hs,he,hu⟩

theorem small_total (h : ¬ Split I w l u) (B : Finset ι)
    (hb : B ⊆ small I w l) (h₁ : (∑ i ∈ B, w i) < l)
    (h₂ : (∑ i ∈ B, w i) + l ≤ u) (h₃ : 2*l - (∑ i ∈ B, w i) ≤ u) :
    ∑ i ∈ small I w l, w i < l := by
  have hb' : B ⊆ I := hb.trans (filter_subset _ _)
  have hd (S : Finset ι) (hs : S ⊆ small I w l) : ∑ i ∈ S ∪ B, w i < l := by
    induction S using Finset.induction_on with
    | empty => simpa using h₁
    | @insert i S hn ih =>
      have hi := mem_filter.mp (hs (mem_insert_self i S))
      have hs' : S ⊆ small I w l := (subset_insert i S).trans hs
      have ih' := ih hs'
      rw [insert_union]
      by_cases hiB : i ∈ B
      · rw [insert_eq_of_mem (mem_union_right S hiB)]
        exact ih'
      have he : ∑ j ∈ insert i B, w j < l :=
        avoid h (insert_subset hi.1 hb') (by rw [sum_insert hiB]; linarith only [hi.2,h₂])
      rw [sum_insert hiB] at he
      refine avoid h (insert_subset hi.1
        (union_subset (hs'.trans (filter_subset _ _)) hb')) ?_
      rw [sum_insert (show i ∉ S ∪ B by simp [hn,hiB])]
      linarith only [he,ih',h₃]
  simpa only [union_eq_left.mpr hb] using hd (small I w l) (Subset.refl _)

theorem big {i : ι} (h : ¬ Split I w l u) (hi : i ∈ I \ small I w l) :
    u < w i := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  by_contra! hu
  have he : ∑ j ∈ ({i} : Finset ι), w j < l :=
    avoid h (singleton_subset_iff.mpr hi) (by simpa only [sum_singleton] using hu)
  exact hn (mem_filter.mpr ⟨hi,by simpa only [sum_singleton] using he⟩)

def rest (I : Finset ι) (w : ι → ℝ) (i : ι) := ∑ j ∈ I.erase i, w j

/-- Take the shortest large slot. The lower bound b on small mass must be
justified by the actual block. It is not a free bound on a generic coefficient. -/
theorem shortest {d b : ℝ} (h : ¬ Split I w l u) (hlu : l ≤ u) (hw : ∀ i ∈ I, 0 ≤ w i)
    (ht : ∑ i ∈ I, w i = 1 + d) (hl : l ≤ 1 + d)
    (hs : ∑ i ∈ small I w l, w i < l) (hb : b ≤ ∑ i ∈ small I w l, w i) :
    ∃ i ∈ I, u < w i ∧
      (∀ j ∈ I, u < w j → w i ≤ w j) ∧
      (rest I w i < l ∨
        (1+d+b)/2 ≤ rest I w i ∧ u < rest I w i ∧ rest I w i < 1+d-u) := by
  let S := small I w l
  have hS : S ⊆ I := filter_subset _ _
  have hsum : ∑ i ∈ I \ S, w i + ∑ i ∈ S, w i = 1 + d := (sum_sdiff hS).trans ht
  have hn : (I \ S).Nonempty := by
    by_contra! he
    rw [he,sum_empty, zero_add] at hsum
    exact hs.not_ge (hl.trans hsum.ge)
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ w hn
  have hi' := (mem_sdiff.mp hi).1
  have hiS := (mem_sdiff.mp hi).2
  have hu := big h hi
  refine ⟨i,hi',hu,fun j hj hq => hmin j (mem_sdiff.mpr ⟨hj,
    fun ht' => (mem_filter.mp ht').2.not_ge (hlu.trans hq.le)⟩),?_⟩
  have hrest : w i + rest I w i = 1+d := by
    rw [rest,← sum_insert (notMem_erase _ _), insert_erase hi',ht]
  by_cases hj : ∃ j ∈ I \ S, j ≠ i
  · obtain ⟨j,hj,hne⟩ := hj
    have hj' := (mem_sdiff.mp hj).1
    have hjS := (mem_sdiff.mp hj).2
    have hle := sum_le_sum_of_subset_of_nonneg (f := w)
      (insert_subset hi' (insert_subset hj' hS)) (fun k hk _ => hw k hk)
    rw [sum_insert (show i ∉ insert j S by simp [Ne.symm hne,hiS]),sum_insert hjS,ht] at hle
    have hlow : b ≤ ∑ i ∈ S, w i := hb
    have h₀ : 0 ≤ ∑ i ∈ S, w i := sum_nonneg fun k hk => hw k (hS hk)
    have h₁ := hmin j hj
    exact Or.inr ⟨by linarith only [hle,hrest,hlow,h₁],by linarith only [hu,hle,hrest,h₀,h₁],
      by linarith only [hrest,hu]⟩
  · left
    have he : I.erase i = S := by
      ext j
      constructor
      · intro h'
        obtain ⟨hne,hj'⟩ := mem_erase.mp h'
        exact Classical.byContradiction (fun hn' => hj ⟨j,mem_sdiff.mpr ⟨hj',hn'⟩,hne⟩)
      · intro h'
        exact mem_erase.mpr ⟨fun he' => hiS (he' ▸ h'),hS h'⟩
    rw [rest,he]
    exact hs

end PrimeGaps.Grouping
