import PublicColumns

/-! Permute the positions, placing the complement of H first. Inside
each segment use the original increasing order. -/
open Finset
namespace FourSelmer.Pick
noncomputable section
variable {n : ℕ} {H : Finset ℕ}

def clip (n : ℕ) (H : Finset ℕ) := univ.filter fun i : Fin n => i.val ∈ H

def indices (S : Finset (Fin n)) := S.image Fin.val

@[simp] lemma mem_clip (i : Fin n) : i ∈ clip n H ↔ i.val ∈ H := by simp [clip]
@[simp] lemma indices_card (S : Finset (Fin n)) : (indices S).card = S.card :=
  card_image_of_injective _ Fin.val_injective

lemma unclip (h : H ⊆ range n) : indices (clip n H) = H := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_clip j).mp hj
  · intro hi
    exact mem_image.mpr ⟨⟨i,mem_range.mp (h hi)⟩,(mem_clip _).mpr hi,rfl⟩

lemma clip_card (h : H ⊆ range n) : (clip n H).card = H.card := by
  rw [← indices_card,unclip h]

namespace Order
variable (S : Finset (Fin n))

lemma count : Sᶜ.card + S.card = n := by
  simp

def place (i : Fin n) : Fin n :=
  if h : i.val < Sᶜ.card then
    (Sᶜ.orderEmbOfFin rfl) ⟨i.val,h⟩
  else (S.orderEmbOfFin rfl) ⟨i.val-Sᶜ.card,by have := count S; omega⟩

lemma belongs (i : Fin n) : place S i ∈ S ↔ Sᶜ.card ≤ i.val := by
  unfold place
  split
  · next h =>
    have hn := mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl ⟨i.val,h⟩)
    simp [hn,h.not_ge]
  · next h =>
    exact iff_of_true (S.orderEmbOfFin_mem _ _) (le_of_not_gt h)

lemma later {i j : Fin n} (h : i ≤ j) (hi : place S i ∈ S) : place S j ∈ S :=
  (belongs S j).mpr ((belongs S i).mp hi |>.trans h)

lemma increasing {i j : Fin n} (h : i < j) (hs : place S i ∈ S ↔ place S j ∈ S) :
    place S i < place S j := by
  rw [belongs,belongs] at hs
  unfold place
  have hij : i.val < j.val := h
  by_cases hi : i.val < Sᶜ.card
  · have hj : j.val < Sᶜ.card := by omega
    rw [dite_eq_left hi,dite_eq_left hj]
    exact (Sᶜ.orderEmbOfFin rfl).strictMono (show (⟨i.val,hi⟩ : Fin Sᶜ.card) < ⟨j.val,hj⟩ from h)
  · have hj : ¬j.val < Sᶜ.card := by omega
    rw [dite_eq_right hi,dite_eq_right hj]
    apply (S.orderEmbOfFin rfl).strictMono
    rw [Fin.lt_def]
    dsimp
    omega

lemma inj : Function.Injective (place S) := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((increasing S h (by rw [he])).ne he)
  · exact h
  · exact False.elim ((increasing S h (by rw [he])).ne he.symm)

def perm : Equiv.Perm (Fin n) := Equiv.ofBijective (place S) ⟨inj S,Finite.surjective_of_injective (inj S)⟩

end Order

def atIndex (n : ℕ) (H : Finset ℕ) (i : Fin n) := (Order.place (clip n H) i).val
lemma atIndex_lt (i : Fin n) : atIndex n H i < n := (Order.place _ _).isLt
lemma atIndex_inj (n : ℕ) (H : Finset ℕ) : Function.Injective (atIndex n H) :=
  fun _ _ e => Order.inj _ (Fin.ext e)

lemma image_all (n : ℕ) (H : Finset ℕ) : univ.image (atIndex n H) = range n := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (atIndex_lt _)
  · intro hi
    obtain ⟨j,hj⟩ := (Order.perm (clip n H)).surjective ⟨i,mem_range.mp hi⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Fin.val hj⟩

lemma later {i j : Fin n} (hi : atIndex n H i ∈ H) (he : i ≤ j) : atIndex n H j ∈ H :=
  (mem_clip _).mp (Order.later _ he ((mem_clip _).mpr hi))

#print axioms Order.increasing
#print axioms image_all
#print axioms later
end
end FourSelmer.Pick
