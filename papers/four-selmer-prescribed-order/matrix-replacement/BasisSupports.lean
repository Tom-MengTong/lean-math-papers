import VectorPrimes

/-! Completeness of the coordinates used for (L). Every W support and
every zero-sum Y support in integer positions occurs just once. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
noncomputable section
variable {n b t U p : ℕ} {m : List ℕ} {d : Frame (n+1)}
  {H A W : Finset ℕ} {x : Bits (Fin b)} {f : Fin b ↪o Fin (n+1)}

lemma physical_mem (i : Fin b) :
    atIndex (n+1) H (f i) ∈ physical H f x ↔ x i ≠ 0 := by
  constructor
  · intro he
    obtain ⟨j,hj,hr⟩ := mem_image.mp he
    obtain rfl := f.injective (atIndex_inj _ _ hr)
    exact (mem_filter.mp hj).2
  · exact fun h => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma physical_inj (H : Finset ℕ) (f : Fin b ↪o Fin (n+1)) :
    Function.Injective (physical H f) := by
  intro x y he
  funext i
  have h : x i ≠ 0 ↔ y i ≠ 0 := by rw [←physical_mem (H:=H) (f:=f),he,physical_mem]
  rcases bit_zero_or_one (x i) with hx|hx <;> rcases bit_zero_or_one (y i) with hy|hy <;>
    simp_all only [ne_eq,not_true_eq_false,one_ne_zero,not_false_eq_true,iff_false,
      false_iff]

lemma physical_surj (he : univ.image (atIndex (n+1) H ∘ f) = W) (hs : A ⊆ W) :
    ∃! x, physical H f x = A := by
  let v : Bits (Fin b) := fun i => if atIndex (n+1) H (f i) ∈ A then 1 else 0
  have hv : physical H f v = A := by
    apply Subset.antisymm
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      by_contra hn
      exact (mem_filter.mp hi).2 (by simp [v,show atIndex (n+1) H (f i) ∉ A from hn])
    · intro a ha
      have hw := hs ha
      rw [←he] at hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact (physical_mem _).mpr (by simp [v,show atIndex (n+1) H (f i) ∈ A from ha])
  exact ⟨v,hv,fun x hx => physical_inj _ _ (hx.trans hv.symm)⟩

lemma recover_free (ha : A ⊆ free t U m) : completed t U m A \ piv t U m = A := by
  ext i
  simp only [completed,mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right (fun e => h.2 (borrow_sub _ _ _ _ e)),
    fun e => ⟨Or.inl e,(mem_sdiff.mp (ha e)).2⟩⟩

theorem y_complete (ad : Aligned t p U m d) (hl : m.length = n+1)
    (ha : Relation (cols t U m) (positivePositions U m) A) :
    ∃! x, completed t U m (physical (piv t U m) d.right x) = A := by
  have hs : A \ piv t U m ⊆ free t U m := sdiff_subset_sdiff ha.1 (Subset.refl _)
  obtain ⟨x,hx,h⟩ := physical_surj (right_points ad hl) hs
  refine ⟨x,?_,fun y hy => h y ?_⟩
  · exact (piv_ok t U m).completion_unique (completed_ok (ad.y_sub x)) ha
      ((recover_free (ad.y_sub x)).trans hx)
  · rw [←hy,recover_free (ad.y_sub y)]

theorem w_complete (ad : Aligned t p U m d) (hl : m.length = n+1)
    (ha : A ⊆ positivePositions p m) :
    ∃! x, physical (piv t U m) d.left x = A := physical_surj (left_points ad hl) ha

#print axioms y_complete
#print axioms w_complete
end
end FourSelmer.Pick
