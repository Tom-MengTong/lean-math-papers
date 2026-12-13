import PrimeGaps07998.WordExpansion

/-! Attach the two divisor coordinates, retaining the selected product of the remaining factors as a distinct integer. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction
open Truncated
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sets ι} {f : Weights ι}
  {R S : Finset ℕ} {u v : ℕ → ℝ} {L c C t y z : ℝ} {T N : ℕ}

def chosen (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ({none, some none} : Finset (Option (Option ι)))ᶜ

omit [Fintype ι] [DecidableEq ι] in
def twice {α : Type} (r s : α) (a : ι → α) := addCoord r (addCoord s a)

@[simp] theorem prod_chosen (r s : ℕ) (a : Tuple ι) :
    prodAt (chosen ι) (twice r s a) = prodAt univ a := by
  symm
  refine prod_bij (fun i _ => some (some i)) (fun _ _ => by simp [chosen])
    (fun i _ j _ h => Option.some.inj (Option.some.inj h)) ?_ (fun _ _ => rfl)
  rintro (_|_|i) hi
  · simp [chosen] at hi
  · simp [chosen] at hi
  exact ⟨i,mem_univ i,rfl⟩

structure Support (L : ℝ) (R : Finset ℕ) : Prop where
  positive : ∀ r ∈ R, 0 < r
  bounded : ∀ r ∈ R, (r:ℝ) ≤ p L 2

structure Tags (L t : ℝ) (R S : Finset ℕ) : Prop where
  r : Support L R
  s : Support L S
  joint : ∀ r ∈ R, ∀ s ∈ S, Allowed L t r s

omit [Fintype ι] [DecidableEq ι] in
theorem Tags.bounded (h : Tags L t R S) (hf : ∀ i, Slot L (A i) (f i)) :
    Bounded L (twice R S A) := by
  rintro (_|_|i)
  · exact h.r.bounded
  · exact h.s.bounded
  exact (hf i).bounded

theorem Tags.profile (h : Tags L t R S) (hd : Fintype.card ι ≤ 14)
    (hf : ∀ i, Slot L (A i) (f i)) (hu : ∀ r ∈ R, |u r| ≤ HB.B L)
    (hv : ∀ s ∈ S, |v s| ≤ HB.B L) :
    Profile L t (twice R S A) (chosen ι) (twice u v f) := by
  constructor
  · simp only [Fintype.card_option];omega
  · rintro (_|_|i)
    · exact h.r.positive
    · exact h.s.positive
    exact (hf i).positive
  · rintro (_|_|i)
    · exact hu
    · exact hv
    exact (hf i).small
  · rintro (_|_|i) hi
    · simp [chosen] at hi
    · simp [chosen] at hi
    exact (hf i).openable
  · refine ⟨none,some none,by simp,compl_compl _,?_⟩
    exact fun x hx => h.joint _ (mem_full.mp hx none) _ (mem_full.mp hx (some none))

end PrimeGaps.HB
