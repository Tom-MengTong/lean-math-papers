import PrimeGaps07998.RosserPrefix

/-! A canonical factorisation. In descending prime order the right
side accepts a prime exactly when both budgets permit it. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset
variable {P A B A' B' : Finset ℕ} {L : ℝ} {p : ℕ}

def fits (L s : ℝ) (p : ℕ) :=
  s < 0.249*L ∧ s + Height.cost p ≤ 0.250*L
def takeRight (L : ℝ) (B : Finset ℕ) (p : ℕ) :=
  fits L (level (before B p)) p

structure Active (L : ℝ) (A B : Finset ℕ) : Prop where
  sep : Disjoint A B
  drop : ∀ p ∈ A, ¬ takeRight L B p
  keep : ∀ p ∈ B, takeRight L B p

def Choice (L : ℝ) (P B : Finset ℕ) :=
  B ⊆ P ∧ ∀ p ∈ P, (p ∈ B ↔ takeRight L B p)

theorem exists_choice (L : ℝ) (P : Finset ℕ) : ∃ B, Choice L P B := by
  induction P using Finset.induction_on_min with
  | empty => exact ⟨∅,by simp [Choice]⟩
  | insert p P hp ih =>
    obtain ⟨B,hB,he⟩ := ih
    have hn : p ∉ B := fun h => (hp p (hB h)).false
    by_cases h : takeRight L B p
    · refine ⟨insert p B,insert_subset_insert p hB,?_⟩
      intro q hq
      have hle : p ≤ q := (mem_insert.mp hq).elim (fun h => h.ge) fun ht => (hp _ ht).le
      have ht : takeRight L (insert p B) q = takeRight L B q := by
        simp [takeRight,before,filter_insert,not_lt.mpr hle]
      rw [ht,mem_insert]
      rcases mem_insert.mp hq with rfl|hm
      · simp [h]
      · simp only [ne_of_gt (hp q hm),false_or,he q hm]
    · refine ⟨B,hB.trans (subset_insert _ _),?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl|hm
      · simp [hn,h]
      · exact he q hm

theorem unique_choice (h : Choice L P B) (h' : Choice L P B') : B = B' := by
  let bad := P.filter fun p => ¬ (p ∈ B ↔ p ∈ B')
  by_cases hn : bad.Nonempty
  · let p := bad.max' hn
    obtain ⟨hp,hm⟩ := mem_filter.mp (show p ∈ bad from max'_mem bad hn)
    have he : before B p = before B' p := by
      ext q
      rw [mem_before,mem_before]
      by_cases hq : p < q
      · by_cases ht : q ∈ P
        · have hi : q ∈ B ↔ q ∈ B' := by
            by_contra hd
            exact hq.not_ge (le_max' bad q (mem_filter.mpr ⟨ht,hd⟩))
          simp [hi]
        · simp [notMem_mono h.1 ht,notMem_mono h'.1 ht]
      · simp [hq]
    exact False.elim (hm (by rw [h.2 p hp,h'.2 p hp,takeRight,takeRight,he]))
  · ext q
    by_cases hq : q ∈ P
    · exact of_not_not fun ht => hn ⟨q,mem_filter.mpr ⟨hq,ht⟩⟩
    · simp [notMem_mono h.1 hq,notMem_mono h'.1 hq]

theorem exists_active (L : ℝ) (P : Finset ℕ) : ∃ A B, A ∪ B = P ∧ Active L A B := by
  obtain ⟨B,hb,he⟩ := exists_choice L P
  refine ⟨P \ B,B,sdiff_union_of_subset hb,disjoint_left.mpr (fun _ ht => (mem_sdiff.mp ht).2),?_,?_⟩
  · intro p hp ht
    exact (mem_sdiff.mp hp).2 ((he p (mem_sdiff.mp hp).1).mpr ht)
  · exact fun p hp => (he p (hb hp)).mp hp

theorem Active.choice (h : Active L A B) : Choice L (A ∪ B) B := by
  refine ⟨subset_union_right,?_⟩
  intro p hp
  refine ⟨h.keep p,fun ht => ?_⟩
  exact (mem_union.mp hp).resolve_left fun ha => h.drop p ha ht

theorem active_unique (h : Active L A B) (h' : Active L A' B') (he : A ∪ B = A' ∪ B') :
    A = A' ∧ B = B' := by
  have hf := h.choice
  rw [he] at hf
  have hb := unique_choice hf h'.choice
  subst B'
  refine ⟨?_,rfl⟩
  ext p
  have hu := Finset.ext_iff.mp he p
  have h₁ : p ∈ A → p ∉ B := fun hp => disjoint_left.mp h.sep hp
  have h₂ : p ∈ A' → p ∉ B := fun hp => disjoint_left.mp h'.sep hp
  rw [mem_union,mem_union] at hu
  tauto

end PrimeGaps.Rosser
