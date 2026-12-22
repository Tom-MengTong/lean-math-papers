import RetainedTransfer

/-! Translate the support of an actual surviving matrix frequency back
to the original tuple positions, before multiplying any primes. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {n t U p : ℕ} {m : List ℕ} {H J : Finset ℕ} {d : Frame n}
  {v : Bits (Fin n)} {i j : Fin n}

def slots (n : ℕ) (H J : Finset ℕ) := univ.filter fun i : Fin n => atIndex n H i ∈ J
def chosenSet (H : Finset ℕ) (v : Bits (Fin n)) :=
  (univ.filter fun i => v i ≠ 0).image (atIndex n H)

@[simp] lemma slots_mem (j : Fin n) : j ∈ slots n H J ↔ atIndex n H j ∈ J := by
  simp [slots]

lemma slots_image (hs : J ⊆ range n) : (slots n H J).image (atIndex n H) = J := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (slots_mem _).mp hj
  · intro h
    have hw := hs h
    rw [← image_all n H] at hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨j,(slots_mem _).mpr h,rfl⟩

lemma slots_size (hs : J ⊆ range n) : (slots n H J).card = J.card := by
  have he := congrArg Finset.card (slots_image (H:=H) hs)
  rwa [card_image_of_injective _ (atIndex_inj _ _)] at he

lemma in_chosen (hv : v j ≠ 0) : atIndex n H j ∈ chosenSet H v :=
  mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

lemma chosen_ne (H : Finset ℕ) (hv : v ≠ 0) : (chosenSet H v).Nonempty := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact ⟨_,in_chosen (j:=j) hj⟩

@[simp] lemma chosen_zero (H : Finset ℕ) : chosenSet H (0 : Bits (Fin n)) = ∅ := by
  simp [chosenSet]

lemma chosen_sub (hv : ∀ j, v j ≠ 0 → atIndex n H j ∈ J) :
    chosenSet H v ⊆ J := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  exact hv _ (mem_filter.mp hj).2

lemma avoid_current (H : Finset ℕ) {b : ℕ} {e : Fin b ↪o Fin n} (hv : OnSide e i v) :
    atIndex n H i ∉ chosenSet H v := by
  intro hi
  obtain ⟨j,hj,eq⟩ := mem_image.mp hi
  exact (hv j (mem_filter.mp hj).2).2.2.ne ((atIndex_inj n H eq).symm)

structure Aligned (t p U : ℕ) (m : List ℕ) (d : Frame n) : Prop where
  left : ∀ i, i ∈ Set.range d.left ↔ atIndex n (piv t U m) i ∈ positivePositions p m
  right : ∀ i, i ∈ Set.range d.right ↔ atIndex n (piv t U m) i ∈ free t U m

namespace Aligned
variable (a : Aligned t p U m d)
include a
lemma Wset (hv : OnSide d.left i v) :
    chosenSet (piv t U m) v ⊆ positivePositions p m :=
  chosen_sub fun j hj => (a.left j).mp (hv j hj).2.1

lemma Yset (hv : OnSide d.right i v) :
    chosenSet (piv t U m) v ⊆ free t U m :=
  chosen_sub fun j hj => (a.right j).mp (hv j hj).2.1

lemma Ycurrent (hv : OnSide d.right i v) (hne : v ≠ 0) :
    atIndex n (piv t U m) i ∈ free t U m := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact (a.right _).mp (hv _ hj).1

lemma no_later_Y (hi : atIndex n (piv t U m) i ∈ piv t U m) (he : i ≤ j) :
    j ∉ Set.range d.right :=
  fun h => (mem_sdiff.mp ((a.right j).mp h)).2 (later hi he)

lemma no_current_in_Y (hv : OnSide d.right i v) :
    atIndex n (piv t U m) i ∉ completed t U m (chosenSet (piv t U m) v) := by
  by_cases hn : v = 0
  · subst v; simp [completed]
  intro h
  exact (mem_sdiff.mp (a.Ycurrent hv hn)).2 (borrow_sub _ _ _ _
    ((mem_union.mp h).resolve_left (avoid_current _ hv)))

end Aligned

def target (t U : ℕ) (m : List ℕ) (i : Fin n) (v : Bits (Fin n)) : Finset ℕ :=
  if v = 0 then ∅ else {atIndex n (piv t U m) i}

lemma target_free (a : Aligned t p U m d) (hv : OnSide d.right i v) :
    target t U m i v ⊆ free t U m := by
  unfold target
  split
  · exact empty_subset _
  · next h => exact singleton_subset_iff.mpr (a.Ycurrent hv h)

lemma target_avoid (a : Aligned t p U m d) (hv : OnSide d.right i v) :
    atIndex n (piv t U m) i ∉ borrow t U m (target t U m i v) := by
  by_cases hn : v = 0
  · subst v; simp [target]
  exact fun h => (mem_sdiff.mp (a.Ycurrent hv hn)).2 (borrow_sub _ _ _ _ h)

#print axioms Aligned.no_later_Y
#print axioms Aligned.no_current_in_Y
#print axioms target_avoid
end
end FourSelmer.Pick
