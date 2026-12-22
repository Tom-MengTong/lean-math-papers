import DualMoment
import Collisions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The conjugated half of the power expansion uses the very same
index set. Thus a singleton in either half is a singleton in the full
tuple. No independence between the two halves is assumed. -/

open Finset
open scoped ComplexConjugate
namespace FourSelmer.Replace
noncomputable section
variable {X Q : Type} [Fintype Q]

abbrev Slot (k : ℕ) := Fin k ⊕ Fin k

theorem slot_card (k : ℕ) : Fintype.card (Slot k) = 2*k := by
  simp [Slot,two_mul]

def entry {k : ℕ} (u : Q → ℂ) (i : Slot k) (q : Q) : ℂ :=
  Sum.elim (fun _ => u q) (fun _ => conj (u q)) i

def word {k : ℕ} (u : Q → ℂ) (s : Slot k → Q) := ∏ i, entry u i (s i)

theorem expand_word (k : ℕ) (u : Q → ℂ) :
    (‖∑ q, u q‖ : ℂ)^(2*k) = ∑ s : Slot k → Q, word u s := by
  classical
  unfold word
  rw [← Fintype.prod_sum (κ := fun _ : Slot k => Q) (entry u)]
  rw [Fintype.prod_sum_type]
  simp only [entry, Sum.elim_inl, Sum.elim_inr,prod_const,card_univ,
    Fintype.card_fin, ← map_sum, ← mul_pow, Complex.mul_conj',pow_mul]

def correlation {k : ℕ} (T : Finset X) (w : X → ℝ)
    (a : Q → ℂ) (ψ : Q → X → ℂ) (s : Slot k → Q) :=
  ∑ x ∈ T, (w x : ℂ) * word (fun q => a q * ψ q x) s

/-- The exact power identity before estimating any individual tuple. -/
theorem expansion [Nonempty Q] (T : Finset X) (w : X → ℝ)
    (k : ℕ) (a : Q → ℂ) (ψ : Q → X → ℂ) :
    (Fintype.card Q:ℂ)^(2*k) * (moment (2*k) T w (signedAverage a ψ) : ℂ) =
      ∑ s : Slot k → Q, correlation T w a ψ s := by
  classical
  have hQ : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [correlation,moment,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,mul_sum]
  rw [sum_comm (s := univ) (t := T)]
  refine sum_congr rfl fun x hx => ?_
  have he : (Fintype.card Q:ℂ) * signedAverage a ψ x = ∑ q, a q * ψ q x :=
    mul_div_cancel₀ _ hQ
  have h := congrArg (fun z : ℂ => (‖z‖ : ℂ)^(2*k)) he
  rw [norm_mul,Complex.norm_natCast,Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow,
    expand_word k (fun q => a q * ψ q x)] at h
  rw [mul_left_comm, h, mul_sum]

omit [Fintype Q] in
theorem word_le {k : ℕ} (u : Q → ℂ) (hu : ∀ q, ‖u q‖ ≤ 1) (s : Slot k → Q) :
    ‖word u s‖ ≤ 1 := by
  rw [word,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rcases i with i|i
  · exact hu _
  · simpa [entry] using hu (s (.inr i))

omit [Fintype Q] in
theorem correlation_le {T : Finset X} {w : X → ℝ} {a : Q → ℂ} {ψ : Q → X → ℂ}
    (hw : ∀ x ∈ T, 0 ≤ w x) (ha : ∀ q, ‖a q‖ = 1)
    (hψ : ∀ q x, x ∈ T → ‖ψ q x‖ ≤ 1) {k : ℕ} (s : Slot k → Q) :
    ‖correlation T w a ψ s‖ ≤ ∑ x ∈ T, w x := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _ hx)]
  refine mul_le_of_le_one_right (hw _ hx) (word_le _ (fun q => ?_) _)
  rw [norm_mul,ha,one_mul]
  exact hψ q _ hx

#print axioms expansion
#print axioms correlation_le
end
end FourSelmer.Replace
