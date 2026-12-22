import ConicHarmonic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
/-! A finite harmonic estimate for separated sets. No hypothesis on
the location of the center is needed. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
open scoped Classical
variable {ι : Type} {s : Finset ι} {δ : ℝ} {f g : ι → ℝ}

def Apart (s : Finset ι) (f : ι → ℝ) (δ : ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|

lemma Apart.sub (h : Apart s f δ) {t : Finset ι} (ht : t ⊆ s) : Apart t f δ :=
  fun i hi j hj => h i (ht hi) j (ht hj)

lemma Apart.max (h : Apart s f δ) (hp : ∀ i ∈ s, 0 ≤ f i)
    (i : ι) (hi : i ∈ s) (hm : ∀ j ∈ s, f j ≤ f i) :
    (s.card:ℝ)*δ ≤ f i + δ := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    let t := s.erase i
    have hc : s.card = t.card+1 := (card_erase_add_one hi).symm
    rw [hc,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases hn : t.Nonempty
    · obtain ⟨j,hj,hj'⟩ := exists_max_image t f hn
      have ht : t ⊆ s := erase_subset _ _
      have hl := ih t (erase_ssubset hi) (h.sub ht) (fun k hk => hp k (ht hk)) j hj hj'
      have hd := h j (ht hj) i hi (mem_erase.mp hj).1
      rw [abs_of_nonpos (sub_nonpos.mpr (hm _ (ht hj)))] at hd
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]
      linarith [hp i hi]

def har (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)⁻¹

lemma har_inc {n m : ℕ} (h : n ≤ m) : har n ≤ har m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; positivity)

lemma har_le (n : ℕ) : har n ≤ 1+log n := by
  have h := harmonic_le_one_add_log n
  unfold harmonic at h
  push_cast at h
  simpa [har] using h

lemma har_pos (n : ℕ) : 0 ≤ har n := by
  unfold har
  exact sum_nonneg (fun _ _ => by positivity)

#print axioms Apart.max
#print axioms har_le
end
end FourSelmer.Arc
