import Singleton

/-! Pass from residue-class counting to a bound for each word.
The projection, target and model density can all depend on the tuple.
Only the model term cancels. All deviations are charged in ℓ¹. -/
open Finset
namespace FourSelmer.Replace
noncomputable section
variable {X Q R : Type} [Fintype R] [DecidableEq R]

def fiberMass (T : Finset X) (w : X → ℝ) (π : X → R) (r : R) :=
  ∑ x ∈ T with π x = r, w x

theorem fiber_sum (T : Finset X) (w : X → ℝ) (π : X → R) (f : R → ℂ) :
    ∑ x ∈ T, (w x : ℂ) * f (π x) = ∑ r, (fiberMass T w π r : ℂ) * f r := by
  rw [← sum_fiberwise T π (fun x => (w x : ℂ) * f (π x))]
  refine sum_congr rfl fun r _ => ?_
  rw [fiberMass, Complex.ofReal_sum, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

omit [DecidableEq R] in
theorem charge_deviation {m b : R → ℝ} {f : R → ℂ}
    (hf : ∀ r, ‖f r‖ ≤ 1) (hzero : ∑ r, (b r : ℂ) * f r = 0) :
    ‖∑ r, (m r : ℂ) * f r‖ ≤ ∑ r, |m r - b r| := by
  conv_lhs => rhs; rw [← sub_zero (∑ r, (m r : ℂ) * f r), ← hzero, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

theorem residue_bound {T : Finset X} {w : X → ℝ} {a : Q → ℂ} {ψ : Q → X → ℂ}
    {k : ℕ} {s : Slot k → Q} (ha : ∀ q, ‖a q‖ = 1)
    (π : X → R) (b : R → ℝ) (χ : Q → R → ℂ)
    (hproj : ∀ x ∈ T, ∀ i, ψ (s i) x = χ (s i) (π x))
    (hχ : ∀ q r, ‖χ q r‖ ≤ 1) (hs : switches s b χ) :
    ‖correlation T w a ψ s‖ ≤ ∑ r, |fiberMass T w π r - b r| := by
  let f (r : R) := word (fun q => a q * χ q r) s
  have h : correlation T w a ψ s = ∑ r, (fiberMass T w π r : ℂ) * f r := by
    rw [← fiber_sum]
    refine sum_congr rfl fun x hx => congrArg (fun z : ℂ => (w x : ℂ) * z) ?_
    exact prod_congr rfl fun i _ => by simp only [entry,hproj x hx i]
  rw [h]
  refine charge_deviation (fun r => word_le _ (fun q => ?_) s) (complete_zero hs a)
  rw [norm_mul,ha,one_mul]
  exact hχ _ _

/-- This interface permits varying moduli and different finite residue
sets for different words, including disjoint labels. -/
def residueModel {k : ℕ} (s : Slot k → Q) (T : Finset X) (w : X → ℝ)
    (ψ : Q → X → ℂ) (D : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (π : X → Y)
    (b : Y → ℝ) (χ : Q → Y → ℂ),
    (∀ x ∈ T, ∀ i, ψ (s i) x = χ (s i) (π x)) ∧
    (∀ q r, ‖χ q r‖ ≤ 1) ∧ switches s b χ ∧
    ∑ r, |fiberMass T w π r - b r| ≤ D

theorem modeled_bound {k : ℕ} {s : Slot k → Q} {T : Finset X} {w : X → ℝ}
    {a : Q → ℂ} {ψ : Q → X → ℂ} {D : ℝ}
    (ha : ∀ q, ‖a q‖ = 1) (h : residueModel s T w ψ D) :
    ‖correlation T w a ψ s‖ ≤ D := by
  obtain ⟨Y,fin,dec,π,b,χ,hproj,hχ,hs,hD⟩ := h
  exact (residue_bound ha π b χ hproj hχ hs).trans hD

#print axioms residue_bound
#print axioms modeled_bound
end
end FourSelmer.Replace
