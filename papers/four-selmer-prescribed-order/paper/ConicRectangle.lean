import ConicSegment
import ConicBoxFourier

/-! Integer rectangles with arbitrary endpoints and complex tests on
the actual residues of the points, not on the progression indices. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m R : ℕ} [NeZero m] [NeZero R]

def point (m : ℕ) (a c : ℤ) (i j : ℕ) : Pair m :=
  ((a:ZMod m)+(i:ZMod m),(c:ZMod m)+(j:ZMod m))

def rectangle (m : ℕ) [NeZero m] (A b a c : ℤ) (H J : ℕ) (F : Pair R → ℂ) :=
  ∑ i ∈ range H, ∑ j ∈ range J, F (point R a c i j) * psi A b (point m a c i j)

def shift (a c : ℤ) (F : Pair R → ℂ) (w : Pair R) :=
  F (((a:ZMod R),(c:ZMod R)) + w)

theorem shift_sum (a c : ℤ) (F : Pair R → ℂ) :
    ∑ w : Pair R, shift a c F w = ∑ w : Pair R, F w :=
  Fintype.sum_equiv (Equiv.addLeft ((a:ZMod R),(c:ZMod R))) _ _ (fun _ => rfl)

theorem classwise (m : ℕ) [NeZero m] (A b a c : ℤ) (H J : ℕ) (F : Pair R → ℂ) :
    rectangle m A b a c H J F = ∑ w : Pair R,
      shift a c F w * count A b (point m a c w.1.val w.2.val) R
        (width H w.1) (width J w.2) := by
  unfold rectangle
  rw [split_segment H R, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [split_segment J R]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  unfold count
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [point,grid,shift,Prod.mk_add_mk,add_assoc]

#print axioms shift_sum
#print axioms classwise
end
end FourSelmer.Conic
