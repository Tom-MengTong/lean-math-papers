import TupleMoment

/-! A word with a singleton changes sign under a permutation of
residues which flips that coordinate and fixes the others. The main
term may vary from orbit to orbit, for instance with a norm label. -/
open Finset
open scoped ComplexConjugate
namespace FourSelmer.Replace
noncomputable section

variable {Q R : Type} {k : ℕ} {s : Slot k → Q}

theorem word_flip {i : Slot k} (hi : ∀ j, s j = s i → j = i)
    {u v : Q → ℂ} (hone : v (s i) = -u (s i))
    (hrest : ∀ j, s j ≠ s i → v (s j) = u (s j)) :
    word v s = -word u s := by
  classical
  have ha : entry v i (s i) = -entry u i (s i) := by
    rcases i with i|i <;> simp [entry,hone]
  have hb : ∏ j ∈ univ.erase i, entry v j (s j) =
      ∏ j ∈ univ.erase i, entry u j (s j) := by
    refine prod_congr rfl fun j hj => ?_
    have ne := (mem_erase.mp hj).1
    simp only [entry,hrest j (mt (hi j) ne)]
  unfold word
  rw [← mul_prod_erase _ (fun j => entry v j (s j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => entry u j (s j)) (mem_univ i),ha,hb,neg_mul]

/-- Only the coordinates present in the tuple need to transform.
There is no restriction on the dual phases a. -/
def switches (s : Slot k → Q) (b : R → ℝ) (χ : Q → R → ℂ) : Prop :=
  ∃ (i : Slot k) (e : Equiv.Perm R), (∀ j, s j = s i → j = i) ∧
    (∀ y, b (e y) = b y) ∧ (∀ y, χ (s i) (e y) = -χ (s i) y) ∧
    (∀ j, s j ≠ s i → ∀ y, χ (s j) (e y) = χ (s j) y)

theorem complete_zero [Fintype R] {b : R → ℝ} {χ : Q → R → ℂ}
    (h : switches s b χ) (a : Q → ℂ) :
    ∑ y, (b y : ℂ) * word (fun q => a q * χ q y) s = 0 := by
  obtain ⟨i,e,hi,hb,h1,h2⟩ := h
  let f (y : R) := (b y : ℂ) * word (fun q => a q * χ q y) s
  have H (y : R) : f (e y) = -f y := by
    have hu : word (fun q => a q * χ q (e y)) s = - word (fun q => a q * χ q y) s :=
      word_flip hi (by rw [h1,mul_neg]) (fun j hj => by rw [h2 j hj])
    simp only [f,hb,hu,mul_neg]
  have he := Equiv.sum_comp e f
  simp only [H,sum_neg_distrib] at he
  exact neg_eq_self.mp he

#print axioms word_flip
#print axioms complete_zero
end
end FourSelmer.Replace
