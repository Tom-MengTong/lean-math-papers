import QDiff
/-! Recover one factor of frequency decay from a uniform partial-sum
estimate. The quadratic increments have bounded total variation. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section

def initial (f : ℕ → ℂ) (k : ℕ) := ∑ j ∈ range k, f j

lemma abel_exact (f g : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, f j * g j) + (∑ j ∈ range n, initial f (j+1) * (g (j+1)-g j)) =
      initial f n * g n := by
  rw [←sum_add_distrib]
  have h : ∀ j, f j*g j + initial f (j+1)*(g (j+1)-g j) =
      initial f (j+1)*g (j+1) - initial f j*g j := by
    intro j; unfold initial; rw [sum_range_succ]; ring
  simp_rw [h]
  rw [sum_range_sub (fun j => initial f j * g j)]
  simp [initial]

lemma abel_cap {f g : ℕ → ℂ} {V X Y : ℝ} {n : ℕ}
    (hf : ∀ j ≤ n, ‖initial f j‖ ≤ V) (hx : ‖g n‖ ≤ X)
    (hy : ∀ j < n, ‖g (j+1)-g j‖ ≤ Y) :
    ‖∑ j ∈ range n, f j * g j‖ ≤ V * X + n * (V*Y) := by
  have he := eq_sub_of_add_eq (abel_exact f g n)
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul (hf _ le_rfl) hx (norm_nonneg _) ((norm_nonneg _).trans (hf n le_rfl))
  · refine (sum_le_sum (g:=fun _ => V*Y) ?_).trans_eq (by simp)
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (hf _ (mem_range.mp hj)) (hy _ (mem_range.mp hj))
      (norm_nonneg _) ((norm_nonneg _).trans (hf n le_rfl))

#print axioms abel_cap
end
end FourSelmer.Arc
