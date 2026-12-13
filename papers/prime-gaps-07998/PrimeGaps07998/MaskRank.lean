import PrimeGaps07998.MaskNorm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-! A single real comparison of separate labels costs only a binary
logarithm. Compare the ranks, keeping all equalities of labels. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Masks
open Finset
open scoped Classical
variable {α β : Type} {R : Finset α} {S : Finset β} {K : α → β → ℝ} {E : ℝ}

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_le (p : Prop) : |bit p| ≤ 1 := by unfold bit; split <;> simp

theorem Bound.binary (h : Bound R S K E) (k : ℕ)
    (f : α → ℕ) (g : β → ℕ) (hf : ∀ x, f x < 2^k) (hg : ∀ y, g y < 2^k) :
    Bound R S (mask (fun x y => f x < g y) K) (k*E) := by
  induction k generalizing f g with
  | zero =>
    intro u v _ _
    have hn (x : α) (y : β) : ¬ f x < g y := by have := hg y; simp at this; omega
    simp [pair,mask,hn]
  | succ k ih =>
    have h₀ := ih (fun x => f x/2) (fun y => g y/2)
      (fun x => by have he := hf x; rw [pow_succ] at he;omega)
      (fun y => by have he := hg y; rw [pow_succ] at he;omega)
    have h₁ := (h.diagonal (fun x => f x/2) (fun y => g y/2)).weight
      (a:=fun x => bit (f x % 2 = 0)) (b:=fun y => bit (g y % 2 = 1))
      (fun _ => bit_le _) (fun _ => bit_le _)
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (h₀.add h₁).congr fun x _ y _ => ?_
    unfold mask bit
    split_ifs <;> first | omega | ring

def rank (R : Finset α) (f : α → ℝ) (t : ℝ) := (R.filter fun r => f r < t).card

theorem rank_iff (f : α → ℝ) {x : α} (hx : x ∈ R) (t : ℝ) :
    rank R f (f x) < rank R f t ↔ f x < t := by
  unfold rank
  constructor
  · intro h
    by_contra! ht
    apply h.not_ge
    exact card_le_card fun r hr =>
      mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans_le ht⟩
  · intro h
    apply card_lt_card
    refine ⟨fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans h⟩,?_⟩
    intro he
    exact (lt_irrefl _) (mem_filter.mp (he (mem_filter.mpr ⟨hx,h⟩))).2

theorem Bound.compare (h : Bound R S K E) {k : ℕ} (hk : R.card < 2^k)
    (f : α → ℝ) (g : β → ℝ) :
    Bound R S (mask (fun x y => f x < g y) K) (k*E) := by
  have h₀ (t : ℝ) : rank R f t < 2^k := (card_filter_le _ _).trans_lt hk
  refine (h.binary k (fun x => rank R f (f x)) (fun y => rank R f (g y))
    (fun _ => h₀ _) (fun _ => h₀ _)).congr ?_
  intro x hx y _
  simp only [mask,rank_iff f hx]

end PrimeGaps.Masks
