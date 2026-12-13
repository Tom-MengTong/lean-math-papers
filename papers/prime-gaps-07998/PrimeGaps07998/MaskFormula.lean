import PrimeGaps07998.MaskRank

/-! Uniform finite Boolean formulas in comparisons of a row label with
a column label. The exponent is fixed before the scale and both finite
domains, even for highly irregular real labels. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Masks
open Finset
open scoped Classical

variable {ι α β α' β' : Type}

inductive Thin : (ι → α → β → Prop) → Prop
  | lt (f : ι → α → ℝ) (g : ι → β → ℝ) : Thin (fun i x y => f i x < g i y)
  | neg {P : ι → α → β → Prop} (p : Thin P) : Thin (fun i x y => ¬ P i x y)
  | both {P Q : ι → α → β → Prop} (p : Thin P) (q : Thin Q) :
      Thin (fun i x y => P i x y ∧ Q i x y)

namespace Thin
variable {P Q : ι → α → β → Prop}

theorem congr (p : Thin P) (h : ∀ i x y, P i x y ↔ Q i x y) : Thin Q := by
  convert p using 1
  exact funext fun i => funext fun x => funext fun y => propext (h i x y).symm

theorem bound (p : Thin P) :
    ∃ d : ℕ, ∀ i (R : Finset α) (S : Finset β) (K : α → β → ℝ) (E : ℝ) (k : ℕ),
      R.card < 2^k → 0 ≤ E → Bound R S K E →
      Bound R S (mask (P i) K) (((k:ℝ)+2)^d*E) := by
  induction p with
  | lt f g =>
    refine ⟨1,fun i R S K E k hk he h => (h.compare hk (f i) (g i)).le ?_⟩
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) he
  | @neg P _ ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d+1,?_⟩
    intro i R S K E k hk he h
    refine ((h.sub (hd i R S K E k hk he h)).congr ?_).le ?_
    · intro x _ y _
      by_cases hp : P i x y <;> simp [mask,hp]
    · have hh : (1:ℝ) ≤ ((k:ℝ)+2)^d := one_le_pow₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])
      rw [pow_succ]
      have hx : 0 ≤ ((k:ℝ)+2)^d * k := by positivity
      linarith only [mul_le_mul_of_nonneg_right hh he,mul_nonneg hx he]
  | @both P Q _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,hj⟩ := jh
    refine ⟨d+e,?_⟩
    intro i R S K E k hk he h
    rw [pow_add,mul_assoc]
    refine (hd i R S _ _ k hk (by positivity) (hj i R S K E k hk he h)).congr ?_
    intro x _ y _
    by_cases hp : P i x y <;> simp [mask,hp]

theorem pull (p : Thin P) (f : ι → α' → α) (g : ι → β' → β) :
    Thin (fun i x y => P i (f i x) (g i y)) := by
  induction p with
  | lt a b => exact .lt (fun i x => a i (f i x)) (fun i y => b i (g i y))
  | neg _ ih => exact ih.neg
  | both _ _ ih jh => exact ih.both jh

theorem swap (p : Thin P) : Thin (fun i y x => P i x y) := by
  induction p with
  | lt a b =>
    exact (Thin.lt (fun i y => -b i y) (fun i x => -a i x)).congr fun _ _ _ =>
      neg_lt_neg_iff
  | neg _ ih => exact ih.neg
  | both _ _ ih jh => exact ih.both jh

theorem alt (p : Thin P) (q : Thin Q) : Thin (fun i x y => P i x y ∨ Q i x y) :=
  (p.neg.both q.neg).neg.congr fun _ _ _ => by tauto

theorem imp (p : Thin P) (q : Thin Q) : Thin (fun i x y => P i x y → Q i x y) :=
  (p.neg.alt q).congr fun _ _ _ => by tauto

theorem iff (p : Thin P) (q : Thin Q) : Thin (fun i x y => P i x y ↔ Q i x y) :=
  ((p.imp q).both (q.imp p)).congr fun _ _ _ => by tauto

theorem left (f : ι → α → Prop) : Thin (fun i x (_ : β) => f i x) := by
  refine (Thin.lt (fun i x => if f i x then 0 else 1) (fun _ _ => 1)).congr ?_
  intro i x _
  by_cases h : f i x <;> simp [h]

theorem right (g : ι → β → Prop) : Thin (fun i (_ : α) y => g i y) := (left g).swap

theorem le (f : ι → α → ℝ) (g : ι → β → ℝ) : Thin (fun i x y => f i x ≤ g i y) :=
  (Thin.lt g f).swap.neg.congr fun _ _ _ => not_lt

theorem natLT (f : ι → α → ℕ) (g : ι → β → ℕ) : Thin (fun i x y => f i x < g i y) :=
  (Thin.lt (fun i x => (f i x:ℝ)) (fun i y => (g i y:ℝ))).congr
    fun _ _ _ => Nat.cast_lt

theorem natEq (f : ι → α → ℕ) (g : ι → β → ℕ) : Thin (fun i x y => f i x = g i y) :=
  (((natLT f g).neg).both (natLT g f).swap.neg).congr fun _ _ _ => by omega

end Thin
end PrimeGaps.Masks
