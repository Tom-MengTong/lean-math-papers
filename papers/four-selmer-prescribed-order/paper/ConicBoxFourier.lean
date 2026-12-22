import ConicInversion
import ConicInterval

/-! Exact completion of the conic count in a progression rectangle.
The initial pair can absorb arbitrary translates of either interval. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

def grid (x : Pair m) (r : ZMod m) (i j : ℕ) : Pair m :=
  (x.1+r*(i:ZMod m), x.2+r*(j:ZMod m))

def count (A b : ℤ) (x : Pair m) (r : ZMod m) (N K : ℕ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range K, psi A b (grid x r i j)

def term (A b : ℤ) (x : Pair m) (t : ZMod m) (N K : ℕ) (w : Pair m) : ℂ :=
  coeff A b t w * ZMod.stdAddChar (-(t * dot w x)) * (arc N (-w.1) * arc K (-w.2))

omit [NeZero m] in
theorem phase_grid (x w : Pair m) {t r : ZMod m} (hr : t*r=1) (i j : ℕ) :
    -(t * dot w (grid x r i j)) =
    -(t * dot w x) + ((-w.1)*(i:ZMod m) + (-w.2)*(j:ZMod m)) := by
  calc
    _ = -(t * dot w x) + (t*r)*((-w.1)*(i:ZMod m)+(-w.2)*(j:ZMod m)) := by
      unfold dot grid; dsimp; ring
    _ = _ := by rw [hr,one_mul]

theorem completion (A b : ℤ) (x : Pair m) {t r : ZMod m} (ht : IsUnit t)
    (hr : t*r=1) (N K : ℕ) :
    (m:ℂ)^2 * count A b x r N K = ∑ w : Pair m, term A b x t N K w := by
  unfold count
  simp_rw [mul_sum, ← invert A b ht,phase_grid x _ hr,AddChar.map_add_eq_mul]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  unfold term arc
  simp only [mul_assoc,← mul_sum,← sum_mul]

theorem coeff_origin (A b : ℤ) (t : ZMod m) :
    coeff A b t 0 = ∑ z : Pair m, psi A b z := by
  simp [expand_coeff,dot,AddChar.map_zero_eq_one]

theorem remainder (A b : ℤ) (x : Pair m) {t r : ZMod m} (ht : IsUnit t)
    (hr : t*r=1) (N K : ℕ) :
    (m:ℂ)^2 * count A b x r N K - (∑ z : Pair m, psi A b z) * (N*K:ℂ) =
    ∑ w ∈ univ.erase (0:Pair m), term A b x t N K w := by
  rw [completion A b x ht hr,← add_sum_erase _ _ (mem_univ (0:Pair m))]
  have he : term A b x t N K 0 = (∑ z : Pair m, psi A b z) * (N*K:ℂ) := by
    simp [term,coeff_origin,dot,AddChar.map_zero_eq_one]
  rw [he,add_sub_cancel_left]

#print axioms completion
#print axioms remainder
end
end FourSelmer.Conic
