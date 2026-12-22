import GreedyRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace FourSelmer.GreedyRank
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma start (p : ι → ℝ) (k : ℕ) (l : List ι) (hl : l.Nodup)
    (hp : ∀ i ∈ l, 49/100 ≤ p i ∧ p i ≤ 51/100) :
    ∀ (A : Mat ι) {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ι),
    IsUnit (A.submatrix f f) → (∀ a, f a ∉ l) →
    below p k l A ≤ (151/200)^l.length * 2^k / 2^Fintype.card κ := by
  induction l with
  | nil =>
    intro A κ _ _ f hu _
    have h := rank_submatrix_le A f f
    rw [rank_of_isUnit _ hu] at h
    simp only [below, List.length_nil, pow_zero, one_mul]
    split
    · apply (one_le_div (by positivity)).2
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · positivity
  | cons i l ih =>
    intro A κ _ _ f hu hf
    obtain ⟨ni, nd⟩ := List.nodup_cons.mp hl
    have H := ih nd (fun j hj => hp j (List.mem_cons_of_mem i hj))
    have hi : ∀ a, f a ≠ i := fun a e => hf a (List.mem_cons.mpr (.inl e))
    have ht : ∀ a, f a ∉ l := fun a h => hf a (List.mem_cons_of_mem i h)
    have old (b : ZMod 2) := H (put A i b) f (by rw [keep A i f hi]; exact hu) ht
    obtain ⟨b, hb⟩ := grow A i f hi hu
    have new := H (put A i b) (extend i f) hb (by
      rintro (a|u)
      · exact ht a
      · exact ni)
    rw [Fintype.card_sum, Fintype.card_unit, pow_succ, ← div_div] at new
    obtain ⟨lo,up⟩ := hp i (by simp)
    rw [below, List.length_cons, pow_succ]
    refine (step lo up (by positivity) (old 0) (old 1) ?_).trans (by right; ring)
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b with h | h
    · subst b; exact .inl new
    · subst b; exact .inr new

theorem rank_tail (p : ι → ℝ) (k : ℕ) (l : List ι) (hl : l.Nodup)
    (hp : ∀ i ∈ l, 49/100 ≤ p i ∧ p i ≤ 51/100) (A : Mat ι) :
    below p k l A ≤ (151/200)^l.length * 2^k := by
  have h := start p k l hl hp A (fun x : Empty => x.elim)
    (by rw [isUnit_iff_isUnit_det]; simp) (by intro x; exact x.elim)
  simpa using h

theorem quarter (p : ι → ℝ) (k : ℕ) (l : List ι) (hl : l.Nodup)
    (hp : ∀ i ∈ l, 49/100 ≤ p i ∧ p i ≤ 51/100) (A : Mat ι) (hk : 4*k ≤ l.length) :
    below p k l A ≤ (2/3)^k := by
  apply (rank_tail p k l hl hp A).trans
  calc
    _ ≤ (151/200 : ℝ)^(4*k) * 2^k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

#print axioms quarter
end FourSelmer.GreedyRank
