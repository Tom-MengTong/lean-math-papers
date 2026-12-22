import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Finite Walsh inversion for the current group of entries in §7.
A bit which the test ignores cannot occur in a surviving frequency. -/
open Finset

namespace FourSelmer
namespace Replace
noncomputable section

variable {ι : Type} [Fintype ι]

abbrev Bit := ZMod 2
abbrev Bits (ι : Type) := ι → Bit

def sgn (x : Bit) : ℂ := if x = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem bit_zero_or_one : ∀ a : Bit, a=0 ∨ a=1 := by decide

theorem sgn_add (x y : Bit) : sgn (x+y) = sgn x * sgn y := by
  rcases bit_zero_or_one x with rfl|rfl <;> rcases bit_zero_or_one y with rfl|rfl <;>
    simp [show (1:Bit)+1=0 by decide]

@[simp] theorem norm_sgn (x : Bit) : ‖sgn x‖ = 1 := by
  simp [sgn]; split <;> simp

def walsh (a x : Bits ι) := sgn (∑ i, a i * x i)

theorem walsh_swap (a x : Bits ι) : walsh a x = walsh x a := by
  unfold walsh
  simp only [mul_comm]

theorem walsh_add (a x y : Bits ι) :
    walsh a (x + y) = walsh a x * walsh a y := by
  simp only [walsh,Pi.add_apply,mul_add,sum_add_distrib,sgn_add]

@[simp] theorem walsh_zero (a : Bits ι) : walsh 0 a = 1 := by simp [walsh]
@[simp] theorem norm_walsh (a x : Bits ι) : ‖walsh a x‖ = 1 := norm_sgn _

variable [DecidableEq ι]

theorem walsh_single (a : Bits ι) (i : ι) :
    walsh a (Pi.single i 1) = sgn (a i) := by
  unfold walsh
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The pointwise symmetry assumption includes every ignored padding bit. -/
theorem absent (φ : Bits ι → ℂ) (a : Bits ι) {i : ι}
    (ha : a i ≠ 0) (hi : ∀ x, φ (x + Pi.single i 1) = φ x) :
    ∑ x, φ x * walsh a x = 0 := by
  have h : a i = 1 := (bit_zero_or_one _).resolve_left ha
  have he := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : Bit)))
    (fun x : Bits ι => φ x * walsh a x)
  simp only [Equiv.coe_addRight,hi,walsh_add,walsh_single,h,sgn_one,
    mul_neg,mul_one,sum_neg_distrib] at he
  exact neg_eq_self.mp he

def mean {α : Type} [Fintype α] (f : α → ℂ) :=
  (∑ x, f x) / (Fintype.card α : ℂ)

theorem mean_bound {α : Type} [Fintype α] {f : α → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖mean f‖ ≤ 1 := by
  cases isEmpty_or_nonempty α with
  | inl h => simp [mean]
  | inr h =>
    rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast
      (Fintype.card_pos : 0 < Fintype.card α)),one_mul]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hf x).trans (by simp))

def fourier (φ : Bits ι → ℂ) (a : Bits ι) := mean (fun x => φ x * walsh a x)

theorem fourier_bound {φ : Bits ι → ℂ} (h : ∀ x, ‖φ x‖ ≤ 1) (a : Bits ι) :
    ‖fourier φ a‖ ≤ 1 := mean_bound fun x => by simp [h x]

theorem fourier_absent {φ : Bits ι → ℂ} {i : ι} {a : Bits ι}
    (ha : a i ≠ 0) (hi : ∀ x, φ (x + Pi.single i 1) = φ x) : fourier φ a = 0 := by
  rw [fourier,mean,absent φ a ha hi,zero_div]

theorem orthogonal (x y : Bits ι) :
    ∑ a, walsh a x * walsh a y = if x = y then (Fintype.card (Bits ι) : ℂ) else 0 := by
  simp_rw [← walsh_add,walsh_swap _ (x+y)]
  split
  · next h =>
    subst y
    have he : x+x = 0 := funext fun i => (show ∀ a : Bit, a+a = 0 by decide) _
    simp [he]
  · next h =>
    have hn : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := hn
    have ne : (x+y) i ≠ 0 := (show ∀ a b : Bit, a ≠ b → a+b ≠ 0 by decide) _ _ hi
    simpa using absent (fun _ => 1) (x+y) ne (fun _ => rfl)

theorem fourier_inverse (φ : Bits ι → ℂ) (x : Bits ι) :
    ∑ a, fourier φ a * walsh a x = φ x := by
  simp only [fourier,mean,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal]
  simp [mul_ite]

theorem step_identity (φ : Bits ι → ℂ) (x : Bits ι) :
    φ x - mean φ = ∑ a ∈ univ.erase 0, fourier φ a * walsh a x := by
  have hs := sum_erase_add univ (fun a => fourier φ a * walsh a x) (mem_univ 0)
  rw [fourier_inverse,walsh_zero,mul_one] at hs
  rw [show fourier φ 0 = mean φ by simp [fourier]] at hs
  exact (sub_eq_iff_eq_add.mpr hs.symm)

#print axioms fourier_inverse
#print axioms step_identity
#print axioms fourier_absent
end
end Replace
end FourSelmer
