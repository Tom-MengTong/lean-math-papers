import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
open Finset
noncomputable section
namespace FourSelmer.Fibers

def phase (z : ℂ) := (‖z‖:ℂ)/z

lemma phase_bound (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [phase,h]
  · simp [phase,div_self (norm_ne_zero_iff.mpr h)]

lemma phase_val (z : ℂ) : phase z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  · exact div_mul_cancel₀ _ h

variable {I J : Type}
def weighted (P : Finset I) (D : Finset J) (f : I → J → ℂ) (C : ℝ) :=
  ∀ (a : I → ℂ) (b : J → ℂ), (∀ i ∈ P, ‖a i‖ ≤ 1) → (∀ j ∈ D, ‖b j‖ ≤ 1) →
    ‖∑ i ∈ P, a i * ∑ j ∈ D, b j * f i j‖ ≤ C

lemma weighted.flip {P : Finset I} {D : Finset J} {f : I → J → ℂ} {C : ℝ}
    (h : weighted P D f C) : weighted D P (fun j i => f i j) C := by
  intro a b ha hb
  have h' := h b a hb ha
  simp_rw [mul_sum] at h' ⊢
  rw [sum_comm]
  simpa only [mul_left_comm] using h'

lemma weighted.rows {P P' : Finset I} {D D' : Finset J} {f : I → J → ℂ} {C : ℝ}
    (h : weighted P D f C) (hp : P' ⊆ P) (hd : D' ⊆ D) :
    ∑ i ∈ P', ‖∑ j ∈ D', f i j‖ ≤ C := by
  classical
  let a (i : I) := if i ∈ P' then phase (∑ j ∈ D', f i j) else 0
  let b (j : J) : ℂ := if j ∈ D' then 1 else 0
  have hv := h a b (fun i _ => by unfold a; split; exact phase_bound _; simp)
    (fun j _ => by unfold b; split <;> simp)
  have he (i : I) : ∑ j ∈ D, b j * f i j = ∑ j ∈ D', f i j := by
    rw [←sum_subset hd (f:=fun j => b j * f i j) (by intro j _ hj; simp [b,hj])]
    exact sum_congr rfl fun j hj => by simp [b,hj]
  simp_rw [he] at hv
  rw [←sum_subset hp (f:=fun i => a i * ∑ j ∈ D', f i j)
    (by intro i _ hi; simp [a,hi])] at hv
  have hs : ∑ i ∈ P', a i * ∑ j ∈ D', f i j =
      ((∑ i ∈ P', ‖∑ j ∈ D', f i j‖:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => by simp [a,hi,phase_val]
  rw [hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun i _ => norm_nonneg _)] at hv
  exact hv
#print axioms weighted.rows
end FourSelmer.Fibers
