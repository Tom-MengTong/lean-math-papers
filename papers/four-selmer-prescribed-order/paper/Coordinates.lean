import Greedy

/-! Literal subset coordinates for the kernel over the field of two elements. -/
open Finset
namespace FourSelmer
noncomputable section

variable {v : ℕ → Vec} {H J A B : Finset ℕ}

theorem double_zero (x : Vec) : x+x = 0 := by
  have ht : ∀ a : F₂, a+a=0 := by decide
  exact funext fun i => ht _

def expansions (v : ℕ → Vec) (H : Finset ℕ) : Submodule F₂ Vec where
  carrier := {x | ∃ T ⊆ H, ∑ j ∈ T, v j = x}
  zero_mem' := ⟨∅,empty_subset _,sum_empty⟩
  add_mem' := by
    rintro x y ⟨S,hs,rfl⟩ ⟨T,ht,rfl⟩
    exact ⟨xorSet S T,union_subset (sdiff_subset.trans hs)
      (sdiff_subset.trans ht),xor_sum v S T⟩
  smul_mem' := by
    rintro a x ⟨T,ht,rfl⟩
    have he : ∀ b : F₂, b=0 ∨ b=1 := by decide
    rcases he a with rfl|rfl
    · exact ⟨∅,empty_subset _,by simp⟩
    exact ⟨T,ht,by simp⟩

theorem Pivots.span (h : Pivots v J H) :
    expansions v H = Submodule.span F₂ (v '' (J : Set ℕ)) := by
  apply le_antisymm
  · rintro x ⟨T,ht,rfl⟩
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span
      ⟨i,h.sub (ht hi),rfl⟩
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi,rfl⟩
  by_cases he : i ∈ H
  · exact ⟨{i},singleton_subset_iff.mpr he,by simp⟩
  obtain ⟨T,ht,_,hv⟩ := h.skip i hi he
  exact ⟨T,ht,hv⟩

def Relation (v : ℕ → Vec) (J A : Finset ℕ) : Prop :=
  A ⊆ J ∧ ∑ i ∈ A, v i = 0

theorem Pivots.completion_unique (h : Pivots v J H)
    (ha : Relation v J A) (hb : Relation v J B) (hs : A \ H = B \ H) :
    A = B := by
  have he : xorSet A B ⊆ H := by
    intro i hi
    have hiff : i ∈ A \ H ↔ i ∈ B \ H := by rw [hs]
    simp only [xorSet,mem_union,Finset.mem_sdiff] at hi hiff
    tauto
  have hz : xorSet A B = ∅ :=
    h.zero_sum he (by rw [xor_sum,ha.2,hb.2,add_zero])
  ext i
  have hn : i ∉ xorSet A B := by simp [hz]
  simp only [xorSet,mem_union,Finset.mem_sdiff] at hn
  tauto

/-- The free coordinates on J minus H parametrize the entire kernel.
For a singleton free coordinate i this gives the basis vector i plus H_i. -/
theorem Pivots.completion (h : Pivots v J H) (ha : A ⊆ J \ H) :
    ∃! T : Finset ℕ, Relation v J T ∧ T \ H = A := by
  have hs : ∑ i ∈ A, v i ∈ expansions v H := by
    rw [h.span]
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span
      ⟨i,(mem_sdiff.mp (ha hi)).1,rfl⟩
  obtain ⟨B,hb,hv⟩ := hs
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hij =>
    (mem_sdiff.mp (ha hi)).2 (hb hij)
  have hr : Relation v J (A ∪ B) :=
    ⟨union_subset (ha.trans sdiff_subset) (hb.trans h.sub),
      by rw [sum_union hd,hv,double_zero]⟩
  have he : (A ∪ B) \ H = A := by
    ext i
    simp only [Finset.mem_sdiff,mem_union]
    exact ⟨fun ⟨hi,hn⟩ => hi.resolve_right (fun e => hn (hb e)),
      fun hi => ⟨.inl hi,(mem_sdiff.mp (ha hi)).2⟩⟩
  exact ⟨_,⟨hr,he⟩,fun _ hw => h.completion_unique hw.1 hr (hw.2.trans he.symm)⟩

theorem Pivots.singleton (h : Pivots v J H) {i : ℕ} (hi : i ∈ J \ H)
    (hb : B ⊆ H) (hv : ∑ j ∈ B, v j = v i) :
    Relation v J (insert i B) ∧ (insert i B) \ H = {i} := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
  refine ⟨⟨insert_subset hj (hb.trans h.sub),?_⟩,?_⟩
  · rw [sum_insert (fun he => hn (hb he)),hv,double_zero]
  ext j
  simp only [Finset.mem_sdiff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hij,hj'⟩
    exact hij.resolve_right fun e => hj' (hb e)
  · rintro rfl
    exact ⟨.inl rfl,hn⟩

#print axioms Pivots.span
#print axioms Pivots.completion
#print axioms Pivots.singleton
end
end FourSelmer
