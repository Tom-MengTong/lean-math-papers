import Coordinates
import Mathlib.Data.Finset.Powerset

/-! Dimension count by deleting one coordinate in a binary hyperplane. -/
open Finset
namespace FourSelmer
noncomputable section

variable {P H J : Finset ℕ} {p : ℕ} {x y : Vec} {v : ℕ → Vec}

def projectBits (P : Finset ℕ) (p : ℕ) (x : Vec) :=
  (P.erase p).filter fun i => x i = 1

theorem project_inj (hp : p ∈ P) (hx : x ∈ plane P) (hy : y ∈ plane P)
    (he : projectBits P p x = projectBits P p y) : x = y := by
  have heq (i : ℕ) (hi : i ∈ P.erase p) : x i = y i := by
    have h : i ∈ projectBits P p x ↔ i ∈ projectBits P p y := by rw [he]
    simp only [projectBits,mem_filter,hi,true_and] at h
    rcases two_cases (x i) with h₁|h₁
    · rcases two_cases (y i) with h₂|h₂
      · exact h₁.trans h₂.symm
      exact (zero_ne_one (h₁.symm.trans (h.mpr h₂))).elim
    exact h₁.trans (h.mp h₁).symm
  funext i
  by_cases he' : i = p
  · subst i
    have h₁ := (sum_erase_add _ x hp).trans hx.2
    have h₂ := (sum_erase_add _ y hp).trans hy.2
    rw [sum_congr rfl heq] at h₁
    exact add_left_cancel (h₁.trans h₂.symm)
  by_cases hi : i ∈ P
  · exact heq i (mem_erase.mpr ⟨he',hi⟩)
  exact (hx.1 i hi).trans (hy.1 i hi).symm

theorem project_onto (hp : p ∈ P) {T : Finset ℕ} (ht : T ⊆ P.erase p) :
    ∃ x ∈ plane P, projectBits P p x = T := by
  let y : Vec := fun i => if i ∈ T then 1 else 0
  let z := ∑ i ∈ P.erase p, y i
  let x : Vec := fun i => if i = p then z else y i
  have h (i : ℕ) (hi : i ∈ P.erase p) : x i = y i :=
    ite_eq_right (mem_erase.mp hi).1
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i hi
    have hp' : i ≠ p := by rintro rfl; contradiction
    have hn : i ∉ T := fun e => hi (mem_erase.mp (ht e)).2
    simp [x,hp',y,hn]
  · rw [← sum_erase_add _ x hp,sum_congr rfl h,show x p = z from ite_eq_left rfl]
    exact (show ∀ a : F₂, a+a=0 by decide) z
  ext i
  rw [projectBits,mem_filter]
  constructor
  · rintro ⟨hi,hx⟩
    rw [h i hi] at hx
    by_contra hn
    simp [y,hn] at hx
  · intro hi
    exact ⟨ht hi, by rw [h i (ht hi)]; simp [y,hi]⟩

theorem Pivots.card (h : Pivots v J H) (hp : p ∈ P)
    (hs : Submodule.span F₂ (v '' (J : Set ℕ)) = plane P) :
    H.card = P.card - 1 := by
  have he := h.span.trans hs
  have hm (T : Finset ℕ) (ht : T ∈ H.powerset) : ∑ i ∈ T, v i ∈ plane P := by
    rw [← he]
    exact ⟨T,mem_powerset.mp ht,rfl⟩
  have hc : H.powerset.card = (P.erase p).powerset.card := by
    refine card_bij (fun T _ => projectBits P p (∑ i ∈ T, v i))
      (fun T _ => mem_powerset.mpr (filter_subset _ _)) ?_ ?_
    · intro A ha B hb eq
      exact h.sum_unique (mem_powerset.mp ha) (mem_powerset.mp hb)
        (project_inj hp (hm _ ha) (hm _ hb) eq)
    · intro T ht
      obtain ⟨x,hx,hp'⟩ := project_onto hp (mem_powerset.mp ht)
      rw [← he] at hx
      obtain ⟨S,hs',rfl⟩ := hx
      exact ⟨S,mem_powerset.mpr hs',hp'⟩
  rw [card_powerset,card_powerset,card_erase_of_mem hp] at hc
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc

#print axioms Pivots.card
end
end FourSelmer
