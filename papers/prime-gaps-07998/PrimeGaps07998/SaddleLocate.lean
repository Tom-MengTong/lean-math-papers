import PrimeGaps07998.SaddleNear
import PrimeGaps07998.SaddleAway

/-! Each entire central interval lies in the correct discrete arc
after intersection with the support. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle.Centre
open Finset Osc Real

variable {A Q X s r : ℝ} {q : ℤ} {l : ℕ} (h : Centre A Q s r)
include h

theorem left_gap (hq : q ≤ pos Q s r (-radius A)) :
    (q:ℝ)+1+A^2/8 ≤ s := by
  have he : (q:ℝ) ≤ grid Q s r ↑(-radius A) := Int.le_floor.mp hq
  have hb := h.quadratic (show |(↑(-radius A):ℝ)| ≤ A^2 by
    rw [Int.cast_neg,abs_neg,abs_of_pos (Int.cast_pos.mpr h.rad_pos)];exact h.rad.2)
  have hr := mul_le_mul_of_nonneg_right h.rl (show 0 ≤ (radius A:ℝ) from (Int.cast_pos.mpr h.rad_pos).le)
  have ht : 100 ≤ A^2 := by nlinarith [h.big]
  unfold grid at he
  push_cast at he hb
  linarith [h.rad]

theorem right_gap (hq : pos Q s r (radius A) < q) :
    s+A^2/8 ≤ (q:ℝ) := by
  have he : grid Q s r ↑(radius A) < q := Int.floor_lt.mp hq
  have hb := h.quadratic (show |(radius A:ℝ)| ≤ A^2 by
    rw [abs_of_pos (Int.cast_pos.mpr h.rad_pos)];exact h.rad.2)
  have hr := mul_le_mul_of_nonneg_right h.rl (show 0 ≤ (radius A:ℝ) from (Int.cast_pos.mpr h.rad_pos).le)
  unfold grid at he
  linarith [h.rad,sq_nonneg A]

theorem inside (hn : q ∈ near A Q s r) : |(q:ℝ)-s| ≤ 3*A^2 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have he : grid Q s r ↑(-radius A) < q := Int.floor_lt.mp hl
  have hf : (q:ℝ) ≤ grid Q s r ↑(radius A) := Int.le_floor.mp hu
  have hb : |(radius A:ℝ)| ≤ A^2 := by
    rw [abs_of_pos (Int.cast_pos.mpr h.rad_pos)];exact h.rad.2
  have ht : |(↑(-radius A):ℝ)| ≤ A^2 := by rw [Int.cast_neg,abs_neg];exact hb
  rw [abs_le];constructor <;> linarith [abs_le.mp (h.drift ht),abs_le.mp (h.drift hb)]

theorem close (hn : q ∈ near A Q s r) (hq : q ∈ support Q) :
    |s^2-(q:ℝ)*(q+1)| ≤ 24*A^2*Q := by
  obtain ⟨hl,hu⟩ := in_support.mp hq
  have ht : |s+(q:ℝ)| ≤ 7*Q := by rw [abs_le];constructor <;> linarith [h.ranges,h.qp]
  rw [show s^2-(q:ℝ)*(q+1) = (s-q)*(s+q)-q by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_sub_comm,abs_of_pos (show 0 < (q:ℝ) by linarith [h.qp])]
  have he := mul_le_mul (h.inside hn) ht (abs_nonneg _) (by positivity)
  linarith only [he,hu,mul_le_mul_of_nonneg_right h.sqm h.qp.le,h.qp]

theorem correct (he : X = l*s^2) (hl : 200*(l:ℝ) ≤ A)
    (hn : q ∈ near A Q s r) (hq : q ∈ support Q) : q ∈ arc Q X l := by
  have hx : 0 ≤ X := by rw [he];positivity
  have hp := h.qp
  have hd := (denom_bounds h.qb hq).1
  have hb : 0 < (q:ℝ)*(q+1) := lt_of_lt_of_le (by positivity) hd
  have hm : |speed X q-l| < 1/2 := by
    rw [speed,he,div_sub' hb.ne',mul_comm ((q:ℝ)*(q+1)) (l:ℝ),← mul_sub,abs_div,abs_of_pos hb,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _),div_lt_iff₀ hb]
    have hh : 200*(l:ℝ)*A^2 ≤ Q := by
      linarith only [h.eq,mul_le_mul_of_nonneg_right hl (sq_nonneg A)]
    linarith only [hd,mul_le_mul_of_nonneg_right hh hp.le,sq_pos_of_pos hp,
      mul_le_mul_of_nonneg_left (h.close hn hq) (Nat.cast_nonneg (α := ℝ) l)]
  apply (arc_test h.qb hx hq).mpr
  constructor <;> linarith [abs_lt.mp hm]

end PrimeGaps.Saddle.Centre
