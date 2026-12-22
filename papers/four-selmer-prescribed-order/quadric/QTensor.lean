import QMass
/-! Products of discrete transforms. For the complement of the zero
frequency at least one coordinate supplies the gain. -/
open Finset
namespace FourSelmer.Arc
noncomputable section
open scoped Classical

structure Budget {X : Type} [Fintype X] (f : X → ℂ) (Z : X → Prop) (C r : ℝ) : Prop where
  full : (∑ x, ‖f x‖) ≤ C
  rest : (∑ x, if Z x then 0 else ‖f x‖) ≤ C*r

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → ℂ} {g : Y → ℂ}
    {Z : X → Prop} {W : Y → Prop} {B C r s : ℝ}

theorem Budget.pair (a : Budget f Z B r) (b : Budget g W C s) :
    Budget (fun p : X × Y => f p.1 * g p.2) (fun p => Z p.1 ∧ W p.2) (B*C) (r+s) := by
  have hb := (sum_nonneg (fun x _ => norm_nonneg (f x))).trans a.full
  have hc := (sum_nonneg (fun y _ => norm_nonneg (g y))).trans b.full
  have hr := (sum_nonneg (fun x _ => show 0 ≤ if Z x then (0:ℝ) else ‖f x‖ by
    split <;> positivity)).trans a.rest
  constructor
  · rw [Fintype.sum_prod_type]
    simp only [norm_mul,←mul_sum,←sum_mul]
    exact mul_le_mul a.full b.full (by positivity) hb
  · rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x, ∑ y,
        ((if Z x then (0:ℝ) else ‖f x‖)*‖g y‖ + ‖f x‖*(if W y then 0 else ‖g y‖)) := by
        refine sum_le_sum (fun x _ => sum_le_sum fun y _ => ?_)
        by_cases hz : Z x <;> by_cases hw : W y <;> simp [hz,hw]; positivity
      _ = (∑ x, if Z x then 0 else ‖f x‖)*(∑ y, ‖g y‖) +
          (∑ x, ‖f x‖)*(∑ y, if W y then 0 else ‖g y‖) := by
        simp only [sum_add_distrib,sum_mul_sum]
      _ ≤ (B*r)*C + B*(C*s) := by
        refine add_le_add (mul_le_mul a.rest b.full (by positivity) hr)
          (mul_le_mul a.full b.rest ?_ hb)
        exact sum_nonneg (fun _ _ => by split <;> positivity)
      _ = _ := by ring

#print axioms Budget.pair
end
end FourSelmer.Arc
