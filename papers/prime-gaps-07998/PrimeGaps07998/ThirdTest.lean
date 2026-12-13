import PrimeGaps07998.ShiftDerivative
import PrimeGaps07998.VanDerCorput

/-! Third derivative test with explicit constants and a free shift length. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Real Finset

theorem sum_inverse_sqrt (H : ℕ) :
    (∑ k ∈ Icc 1 H, 1 / √(k:ℝ)) ≤ 2 * √(H:ℝ) := by
  induction H with
  | zero => simp
  | succ h ih =>
    rw [sum_Icc_succ_top (by omega)]
    refine (add_le_add_left ih _).trans ?_
    push_cast
    have hp : 0 < (h:ℝ)+1 := by positivity
    rw [← le_sub_iff_add_le',div_le_iff₀ (Real.sqrt_pos.mpr hp)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) h),sq_sqrt hp.le,
      sq_nonneg (√((h:ℝ)+1) - √(h:ℝ))]

variable {F g q : ℝ → ℝ} {a b : ℤ} {l u : ℝ} {H : ℕ}

theorem off_estimate (hab : a ≤ b) (hl : 0 < l) (hu : l ≤ u)
    (hF : Along F g a ((b:ℝ)+1)) (hg : Along g q a ((b:ℝ)+1))
    (hq : Slopes q a ((b:ℝ)+1) l u) (H : ℕ) :
    off (sample F) a b H ≤ ((u*H*((b:ℝ)-a+1)+2)*(10/√l))*(2*√(H:ℝ)) := by
  have hu' := hl.trans_le hu
  have ha : 0 < (b:ℝ)-a+1 := by linarith [Int.cast_le (R:=ℝ) |>.mpr hab]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inverse_sqrt H) (by positivity))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  refine (gap_estimate hab hl hu hk₁ hF hg hq).trans ?_
  rw [sqrt_mul hl.le, mul_assoc (_+2) (10/√l) _,div_mul_div_comm,mul_one]
  gcongr

theorem derivative_third (hab : a ≤ b) (hl : 0 < l) (hu : l ≤ u)
    (hF : Along F g a ((b:ℝ)+1)) (hg : Along g q a ((b:ℝ)+1))
    (hq : Slopes q a ((b:ℝ)+1) l u) (hH : 0 < H) :
    ‖segment (sample F) a b‖ ^ 2 ≤
      (((b:ℝ)-a+1)+H) * (((b:ℝ)-a+1)/H +
        40*(u*H*((b:ℝ)-a+1)+2)/√(l*H)) := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have ha : 0 < (b:ℝ)-a+1 := by linarith [Int.cast_le (R:=ℝ) |>.mpr hab]
  rw [← mul_le_mul_iff_of_pos_left (pow_pos hH' 2)]
  refine (van_der_corput (sample F) hab H).trans ?_
  have hb := off_estimate hab hl hu hF hg hq H
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) _)
    hH'.le) (by positivity)) ?_
  apply le_of_eq
  rw [sqrt_mul hl.le]
  have hs := sqrt_pos.mpr hH'
  have ht := sqrt_pos.mpr hl
  field_simp
  ring_nf
  simp only [sq_sqrt hH'.le]
  ring

end PrimeGaps.Osc
