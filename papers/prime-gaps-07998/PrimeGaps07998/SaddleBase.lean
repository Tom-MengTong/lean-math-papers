import PrimeGaps07998.SecondTest
import PrimeGaps07998.AbelWeight
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrete stationary phase at a reciprocal saddle

Write Q=A³. For a fixed integer frequency and centre s, the parabolic
grid s + λk + k²/(2Q), λ²=s/Q, has an exact fourth-order defect.
Rounding each grid point will be paid by Abel summation.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Osc Finset Real

theorem oscillation (x y : ℝ) : ‖e x - e y‖ ≤ 8*|x-y| := by
  have hx : e x - e y = (e (x-y)-1)*e y := by
    rw [sub_mul,one_mul,← e_add,sub_add_cancel]
  rw [hx,norm_mul,norm_e,mul_one,e,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

def tent (Q x : ℝ) := max 0 (1-|x/Q-3/2|)

theorem tent_nn (Q x : ℝ) : 0 ≤ tent Q x := le_max_left _ _
theorem tent_le (Q x : ℝ) : tent Q x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem tent_lip {Q : ℝ} (hq : 0 < Q) (x y : ℝ) :
    |tent Q x - tent Q y| ≤ |x-y|/Q := by
  have hh := abs_abs_sub_abs_le_abs_sub (x/Q-3/2) (y/Q-3/2)
  rw [sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hq] at hh
  have ht := abs_le.mp hh
  unfold tent
  rw [abs_le]
  rcases le_total 0 (1-|x/Q-3/2|) with hx|hx <;>
    rcases le_total 0 (1-|y/Q-3/2|) with hy|hy
  all_goals first | rw [max_eq_right hx] | rw [max_eq_left hx]
  all_goals first | rw [max_eq_right hy] | rw [max_eq_left hy]
  all_goals constructor <;> linarith [abs_nonneg (x/Q-3/2),abs_nonneg (y/Q-3/2)]

theorem tent_zero {Q x : ℝ} (hq : 0 < Q) (h : x ≤ Q/2 ∨ 5*Q/2 ≤ x) :
    tent Q x = 0 := by
  apply max_eq_left
  rcases h with h|h
  · have ht : x/Q ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
    linarith [neg_le_abs (x/Q-3/2)]
  · have ht : 5/2 ≤ x/Q := (le_div_iff₀ hq).mpr (by linarith)
    linarith [le_abs_self (x/Q-3/2)]

theorem tent_lower {Q x : ℝ} (hq : 0 < Q) (hl : Q ≤ x) (hu : x ≤ 2*Q) :
    1/2 ≤ tent Q x := by
  have ht : 1 ≤ x/Q := (le_div_iff₀ hq).mpr (by linarith)
  have he : x/Q ≤ 2 := (div_le_iff₀ hq).mpr hu
  apply le_trans _ (le_max_right _ _)
  linarith [(abs_le.mpr (by constructor <;> linarith) : |x/Q-3/2| ≤ 1/2)]

structure Scale (A Q : ℝ) : Prop where
  big : 1000 ≤ A
  eq : A^3 = Q

def radius (A : ℝ) : ℤ := ⌊A^2⌋
def band (A : ℝ) := Icc (-radius A) (radius A-1)
def wave (Q l x : ℝ) := l*x^2/Q
def gauss (A Q l : ℝ) := ∑ k ∈ band A, e (wave Q l k)
def grid (Q s r x : ℝ) := s + r*x + x^2/(2*Q)
def pos (Q s r : ℝ) (k : ℤ) := ⌊grid Q s r k⌋
def tile (Q s r : ℝ) (k : ℤ) := Ioc (pos Q s r k) (pos Q s r (k+1))
def near (A Q s r : ℝ) := Ioc (pos Q s r (-radius A)) (pos Q s r (radius A))

variable {A Q l : ℝ} {k : ℤ}

namespace Scale
variable (h : Scale A Q)
include h

theorem ap : 0 < A := by linarith [h.big]
theorem a1 : 1 ≤ A := by linarith [h.big]
theorem qp : 0 < Q := by rw [← h.eq]; exact pow_pos h.ap _
theorem big₂ : 1000*A^2 ≤ Q := by
  rw [← h.eq]
  linarith only [mul_le_mul_of_nonneg_right h.big (sq_nonneg A)]
theorem rad : A^2/2 ≤ (radius A:ℝ) ∧ (radius A:ℝ) ≤ A^2 := by
  have ha := h.big
  exact ⟨by unfold radius; nlinarith [Int.lt_floor_add_one (A^2)],Int.floor_le _⟩
theorem rad_pos : (0:ℤ) < radius A :=
  Int.cast_pos.mp (lt_of_lt_of_le (by have := h.ap;positivity) h.rad.1)
theorem sqm : 1 ≤ A^2 := one_le_pow₀ h.a1
theorem within (hk : k ∈ band A) : |(k:ℝ)| ≤ A^2 := by
  rw [band,mem_Icc] at hk
  have hh : -(radius A:ℝ) ≤ k := by exact_mod_cast hk.1
  have ht : (k:ℝ) ≤ radius A := Int.cast_le.mpr (by omega)
  rw [abs_le]
  constructor <;> linarith [h.rad]
theorem count : ((band A).card:ℝ) ≤ 2*A^2 := by
  rw [band,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by have := h.rad_pos;omega)]
  push_cast
  linarith [h.rad]

end Scale
end PrimeGaps.Saddle
