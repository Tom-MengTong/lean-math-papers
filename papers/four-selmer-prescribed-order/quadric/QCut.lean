import QCyclic
import QFour
import QFiber
/-! Completion of both truncated numerator sums in the actual sweep.
We spend a single logarithm uniformly in the grid size. -/
open Finset Real
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P M : ℕ}

def complete {m : ℕ} [NeZero m] (f : (ZMod m)ˣ → ℂ) (u : ZMod m) :=
  ∑ a : (ZMod m)ˣ, ZMod.stdAddChar (u * (↑a⁻¹ : ZMod m)) * f a

def trimmed (M : ℕ) (l : Den P) (b : Bool) (j : ℕ) (f : (ZMod l.val)ˣ → ℂ) :=
  ∑ a : (ZMod l.val)ˣ, if within M l b j a then f a else 0

lemma lift_cut (M : ℕ) (l : Den P) (b : Bool) (j : ℕ) (f : (ZMod l.val)ˣ → ℂ) :
    ∃ k : ℕ, (l.val:ℂ)*trimmed M l b j f =
      ∑ u : ZMod l.val, (Conic.arc (l.val-k) u * ZMod.stdAddChar (u*((k:ZMod l.val)-(P:ZMod l.val)))) *
        complete f (-side b u) := by
  obtain ⟨k,_,hk⟩ := section_exists M l b j
  refine ⟨k,?_⟩
  simp only [trimmed,complete,mul_sum]
  rw [sum_comm (s:=(univ:Finset (ZMod l.val)))]
  apply sum_congr rfl
  intro a _
  let z : ZMod l.val := (P:ZMod l.val) + side b (↑a⁻¹ : ZMod l.val)
  trans (∑ u : ZMod l.val, Conic.arc (l.val-k) u * ZMod.stdAddChar (u*((k:ZMod l.val)-z))) * f a
  · rw [terminal]
    simp only [hk,z]
    split <;> simp
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  have he : u * ((k:ZMod l.val)-z) = u*((k:ZMod l.val)-(P:ZMod l.val)) + -side b u * (↑a⁻¹ : ZMod l.val) := by
    cases b <;> simp only [z,side,↓reduceIte,Bool.false_eq_true] <;> ring
  rw [he,AddChar.map_add_eq_mul]
  ring

theorem trim_le (M : ℕ) (l : Den P) (b : Bool) (j : ℕ)
    (f : (ZMod l.val)ˣ → ℂ) {B : ℝ} (h : ∀ u, ‖complete f u‖ ≤ B) :
    ‖trimmed M l b j f‖ ≤ 3 * L P * B := by
  have hl : 0 < (l.val:ℝ) := by exact_mod_cast den_pos l
  have hb : 0 ≤ B := (norm_nonneg _).trans (h 0)
  obtain ⟨k,hk⟩ := lift_cut M l b j f
  apply le_of_mul_le_mul_left _ hl
  rw [←Complex.norm_natCast,←norm_mul,hk]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u : ZMod l.val, ‖Conic.arc (l.val-k) u‖ * B := by
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,Complex.norm_natCast,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (terminal_cost l k) hb

#print axioms lift_cut
#print axioms trim_le
end
end FourSelmer.Arc.Farey
