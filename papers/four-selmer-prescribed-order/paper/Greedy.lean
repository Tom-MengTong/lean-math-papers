import Separation
import Mathlib.Data.Finset.Max

/-! Left-to-right pivot selection in the first paragraph of Section 7.
Indices are positions. Equal or zero columns need no special case. -/

open Finset
namespace FourSelmer
noncomputable section

variable {v : ℕ → Vec} {H J A B : Finset ℕ}

/-- A binary sum of previously accepted columns. -/
def Earlier (v : ℕ → Vec) (H : Finset ℕ) (i : ℕ) : Prop :=
  ∃ T ⊆ H, (∀ j ∈ T, j < i) ∧ ∑ j ∈ T, v j = v i

/-- Exact greedy rule, including the order on the full list of positions. -/
structure Pivots (v : ℕ → Vec) (J H : Finset ℕ) : Prop where
  sub : H ⊆ J
  keep : ∀ i ∈ H, ¬ Earlier v H i
  skip : ∀ i ∈ J, i ∉ H → Earlier v H i

theorem pivots_exist (v : ℕ → Vec) (J : Finset ℕ) : ∃ H, Pivots v J H := by
  classical
  induction J using Finset.induction_on_max with
  | empty => exact ⟨∅,by constructor <;> simp⟩
  | insert a J hlt ih =>
    obtain ⟨H,h⟩ := ih
    by_cases ha : Earlier v H a
    · refine ⟨H,⟨h.sub.trans (subset_insert _ _),h.keep,?_⟩⟩
      intro i hi hn
      rcases mem_insert.mp hi with rfl|h'
      · exact ha
      exact h.skip i h' hn
    refine ⟨insert a H,⟨insert_subset_insert a h.sub,?_,?_⟩⟩
    · rintro i hi ⟨T,ht,he,hs⟩
      have hi' : i ≤ a := (mem_insert.mp hi).elim le_of_eq
        (fun hj => (hlt i (h.sub hj)).le)
      have hr : Earlier v H i := by
        refine ⟨T,fun j hj => ?_,he,hs⟩
        rcases mem_insert.mp (ht hj) with rfl|h'
        · exact False.elim ((he _ hj).not_ge hi')
        exact h'
      rcases mem_insert.mp hi with rfl|h'
      · exact ha hr
      exact h.keep i h' hr
    · intro i hi hn
      have hj := (mem_insert.mp hi).resolve_left (fun e => hn (mem_insert.mpr (.inl e)))
      obtain ⟨T,ht,he,hs⟩ := h.skip i hj (fun e => hn (mem_insert.mpr (.inr e)))
      exact ⟨T,ht.trans (subset_insert _ _),he,hs⟩

theorem Pivots.zero_sum (h : Pivots v J H) (ha : A ⊆ H)
    (hs : ∑ i ∈ A, v i = 0) : A = ∅ := by
  by_contra hn
  have he := nonempty_iff_ne_empty.mpr hn
  let m := A.max' he
  have hm : m ∈ A := max'_mem _ he
  apply h.keep m (ha hm)
  refine ⟨A.erase m,(erase_subset _ _).trans ha,fun j hj =>
    lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1,?_⟩
  have hx := (sum_erase_add _ v hm).trans hs
  have ht : ∀ a : F₂, a + a = 0 := by decide
  have hd : v m + v m = 0 := funext fun i => ht _
  exact add_right_cancel (hx.trans hd.symm)

def xorSet (A B : Finset ℕ) := (A \ B) ∪ (B \ A)

theorem xor_sum (v : ℕ → Vec) (A B : Finset ℕ) :
    ∑ i ∈ xorSet A B, v i = (∑ i ∈ A, v i) + (∑ i ∈ B, v i) := by
  have hd : Disjoint (A \ B) (B \ A) := by
    refine disjoint_left.mpr fun i ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hm : A \ B = A \ (A ∩ B) := by ext i; simp only [Finset.mem_sdiff,mem_inter]; tauto
  have hn : B \ A = B \ (A ∩ B) := by ext i; simp only [Finset.mem_sdiff,mem_inter]; tauto
  rw [xorSet,sum_union hd,hm,hn,sum_sdiff_eq_sub (inter_subset_left),
    sum_sdiff_eq_sub (inter_subset_right)]
  have ht : ∀ a : F₂, a + a = 0 := by decide
  have hz : (∑ i ∈ A ∩ B, v i) + (∑ i ∈ A ∩ B, v i) = 0 := funext fun i => ht _
  rw [sub_add_sub_comm,hz,sub_zero]

theorem Pivots.sum_unique (h : Pivots v J H) (ha : A ⊆ H) (hb : B ⊆ H)
    (hs : ∑ i ∈ A, v i = ∑ i ∈ B, v i) : A = B := by
  have hx : xorSet A B ⊆ H := union_subset (sdiff_subset.trans ha)
    (sdiff_subset.trans hb)
  have he : xorSet A B = ∅ := by
    apply h.zero_sum hx
    rw [xor_sum,hs]
    have ht : ∀ a : F₂, a + a = 0 := by decide
    exact funext fun i => ht _
  ext i
  have hn : i ∉ xorSet A B := by simp [he]
  simp only [xorSet,mem_union,Finset.mem_sdiff] at hn
  tauto

theorem Pivots.unique_column (h : Pivots v J H) {i : ℕ} (hi : i ∈ J \ H) :
    ∃! T : Finset ℕ, T ⊆ H ∧ ∑ j ∈ T, v j = v i := by
  obtain ⟨T,ht,_,hs⟩ := h.skip i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  exact ⟨T,⟨ht,hs⟩,fun _ hw => h.sum_unique hw.1 ht (hw.2.trans hs.symm)⟩

#print axioms pivots_exist
#print axioms Pivots.unique_column
end
end FourSelmer
