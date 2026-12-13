import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite real bilinear tests with two independently bounded columns.
Retaining an equality of two labels costs nothing. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Masks
open Finset
open scoped Classical
variable {α β γ : Type} {R : Finset α} {S : Finset β}
variable {K H : α → β → ℝ} {E F : ℝ}

def pair (R : Finset α) (S : Finset β) (K : α → β → ℝ) (u : α → ℝ) (v : β → ℝ) :=
  ∑ x ∈ R, ∑ y ∈ S, u x * v y * K x y

def Bound (R : Finset α) (S : Finset β) (K : α → β → ℝ) (E : ℝ) : Prop :=
  ∀ u v, (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) → |pair R S K u v| ≤ E

def mask (P : α → β → Prop) (K : α → β → ℝ) (x : α) (y : β) :=
  if P x y then K x y else 0

theorem Bound.le (h : Bound R S K E) (he : E ≤ F) : Bound R S K F :=
  fun u v hu hv => (h u v hu hv).trans he

theorem Bound.congr (h : Bound R S K E) (hh : ∀ x ∈ R, ∀ y ∈ S, K x y = H x y) :
    Bound R S H E := by
  intro u v hu hv
  have e : pair R S K u v = pair R S H u v :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => congrArg _ (hh x hx y hy)
  rw [← e]
  exact h u v hu hv

theorem Bound.add (h : Bound R S K E) (h' : Bound R S H F) :
    Bound R S (fun x y => K x y + H x y) (E+F) := by
  intro u v hu hv
  have he := (abs_add_le (pair R S K u v) (pair R S H u v)).trans
    (add_le_add (h u v hu hv) (h' u v hu hv))
  simpa only [pair,mul_add,sum_add_distrib] using he

theorem Bound.sub (h : Bound R S K E) (h' : Bound R S H F) :
    Bound R S (fun x y => K x y - H x y) (E+F) := by
  intro u v hu hv
  have he := (abs_sub (pair R S K u v) (pair R S H u v)).trans
    (add_le_add (h u v hu hv) (h' u v hu hv))
  simpa only [pair,mul_sub,sum_sub_distrib] using he

theorem Bound.weight (h : Bound R S K E) {a : α → ℝ} {b : β → ℝ}
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ y, |b y| ≤ 1) :
    Bound R S (fun x y => a x * b y * K x y) E := by
  intro u v hu hv
  have h₁ (x : α) : |u x * a x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu _)).trans (ha _)
  have h₂ (y : β) : |v y * b y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv _)).trans (hb _)
  refine le_trans (le_of_eq ?_) (h _ _ h₁ h₂)
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def flip (p : Prop) : ℝ := if p then 1 else -1

theorem flip_le (p : Prop) : |flip p| ≤ 1 := by unfold flip; split <;> simp

theorem Bound.iff (h : Bound R S K E) (P : α → Prop) (Q : β → Prop) :
    Bound R S (mask (fun x y => P x ↔ Q y) K) E := by
  have hn := h.add (h.weight (a:=fun x => flip (P x)) (b:=fun y => flip (Q y))
    (fun _ => flip_le _) (fun _ => flip_le _))
  have ht : Bound R S (fun x y => 2*mask (fun a b => P a ↔ Q b) K x y) (E+E) := by
    refine hn.congr fun x _ y _ => ?_
    by_cases hp : P x <;> by_cases hq : Q y <;> simp [mask,flip,hp,hq] <;> ring
  intro u v hu hv
  have he : pair R S (fun x y => 2*mask (fun a b => P a ↔ Q b) K x y) u v =
      2 * pair R S (mask (fun a b => P a ↔ Q b) K) u v := by
    simp only [pair,Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hh := ht u v hu hv
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith only [hh]

theorem Bound.tests (h : Bound R S K E) (P : α → γ) (Q : β → γ) (T : Finset γ) :
    Bound R S (mask (fun x y => ∀ z ∈ T, P x = z ↔ Q y = z) K) E := by
  induction T using Finset.induction_on with
  | empty => exact h.congr fun _ _ _ _ => by simp [mask]
  | @insert z T _ ih =>
    refine (ih.iff (fun x => P x = z) (fun y => Q y = z)).congr fun x _ y _ => ?_
    by_cases hz : P x = z ↔ Q y = z <;> simp [mask,hz]

theorem Bound.diagonal (h : Bound R S K E) (P : α → γ) (Q : β → γ) :
    Bound R S (mask (fun x y => P x = Q y) K) E := by
  refine (h.tests P Q (R.image P)).congr fun x hx y _ => ?_
  have he : (∀ z ∈ R.image P, P x = z ↔ Q y = z) ↔ P x = Q y :=
    ⟨fun h => ((h _ (mem_image_of_mem P hx)).mp rfl).symm,
     fun h _ _ => by rw [h]⟩
  simp only [mask,he]

end PrimeGaps.Masks
