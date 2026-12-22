import SignedRows

open Finset
noncomputable section
namespace FourSelmer.Fibers
variable {I J X : Type} [DecidableEq X]
def delta (x y : X) : ℂ := if y = x then 1 else 0
def outside (S : Finset X) (y : X) : ℂ := if y ∈ S then 0 else 1
def defect (S : Finset X) (p : I → J → X) (b : I → J → X → ℂ)
    (u : X → ℂ) (i : I) (j : J) := u (p i j) - ∑ x ∈ S, b i j x * u x

variable (S : Finset X) (p : I → J → X) (b : I → J → X → ℂ)
def cost (D : Finset J) (i : I) : ℝ :=
  (∑ x ∈ S, ‖∑ j ∈ D, defect S p b (delta x) i j‖) +
    ‖∑ j ∈ D, defect S p b (outside S) i j‖

theorem control (D : Finset J) (i : I) (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖∑ j ∈ D, defect S p b u i j‖ ≤ cost S p b D i := by
  have he (j : J) : defect S p b u i j =
      (∑ x ∈ S, u x * defect S p b (delta x) i j) + outside S (p i j)*u (p i j) := by
    have hx (x : X) (h : x ∈ S) : defect S p b (delta x) i j =
        (if p i j = x then 1 else 0) - b i j x := by
      simp [defect,delta,mul_ite,h]
    rw [sum_congr rfl (g:=fun x => u x * ((if p i j = x then 1 else 0) - b i j x))
      (fun x h => by rw [hx x h])]
    unfold defect outside
    simp_rw [mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq]
    have hm : ∑ x ∈ S, u x * b i j x = ∑ x ∈ S, b i j x * u x :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hm]
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib,sum_comm]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [←mul_sum,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu x)
  · refine (norm_sum_le _ _).trans ?_
    have he (j : J) : defect S p b (outside S) i j = outside S (p i j) := by
      unfold defect
      rw [sum_eq_zero (by intro x hx; simp [outside,hx]),sub_zero]
    simp_rw [he]
    have hz : ‖∑ j ∈ D, outside S (p i j)‖ = ∑ j ∈ D, ‖outside S (p i j)‖ := by
      have hr (j : J) : outside S (p i j) = (↑‖outside S (p i j)‖:ℂ) := by
        unfold outside; split <;> simp
      conv_lhs => arg 1; arg 2; ext j; rw [hr j]
      rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (sum_nonneg fun _ _ => norm_nonneg _)]
    rw [hz]
    exact sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hu _)
#print axioms control
end FourSelmer.Fibers
