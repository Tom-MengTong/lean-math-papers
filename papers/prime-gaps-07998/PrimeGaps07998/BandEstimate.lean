import PrimeGaps07998.HighBound
import PrimeGaps07998.LowMonomials

/-! The endpoint pair in one band. All constants are independent of both integer subsegments. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

open Finset Ratios
variable {L d s k Y Z c C D : ℝ} {r u : ℤ} {a b : ℕ}
  {J : Finset ℕ} {f : ℕ → ℂ} {W : ℤ → ℂ}

theorem bc_pos (hc : 0 < C) (hl : 0 < L) : 0 < bandCost C L := by
  have := pos L (1-α/2)
  unfold bandCost;positivity

theorem low (h : Slice L d s k) (hc : 0 < C) (hf : k+1-d ≤ s+0.02)
    (hy : exp L ^ 2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*exp L ^ 2) (hl : Z-Y ≤ exp L)
    (g : Frame J a b (p L k) (p L (1+d-s))) (hr : Row (p L s) r u)
    (hd : 0 ≤ D) (hw : ∀ q ∈ Icc r u, ‖W q‖ ≤ D) (he : ∀ j ∈ J, ‖f j‖ ≤ 1) :
    ‖pairedBlock Y Z (p L k) W (atFreq f) (carrier J a b) r u‖ ≤ D*bandCost C L := by
  have hh := (g.box h.kn h.nn).paired_normalized hr (exp_pos L) hy hyz hz hl
    zero_lt_one le_rfl zero_le_one hd (P:=atFreq f) (fun x hx => he x.1 (mem_product.mp hx).1) hw
  rw [Slice.scale_eq] at hh
  have ht := Ratios.square_pos h.kn (pos L (1+d-s)) (pos L s) (pos L (k+1-d)) zero_lt_one
  have hp := pos L (2-α)
  have h₁ := h.lp
  refine hh.trans ?_
  rw [mul_one,mul_comm (16000:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  unfold loss
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (sqrt_nonneg _)) (by norm_num)).trans ?_
  apply le_of_sq_le_sq _ (bc_pos hc h₁).le
  rw [mul_pow,mul_pow,sq_sqrt ht.le,band_sq]
  refine (mul_le_mul_of_nonneg_left (low_square h hf) (sq_nonneg 16000)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hh' : L ≤ ((1+C)*L)^2 := (le_mul_of_one_le_left h₁.le (by linarith : 1 ≤ 1+C)).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) h.hl) (by norm_num))
  linarith only [hh',h₁]

theorem band (h : Slice L d s k) (h₀ : Basic L c) (hc : Law c C)
    (hy : exp L ^ 2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*exp L ^ 2) (hl : Z-Y ≤ exp L)
    (g : Frame J a b (p L k) (p L (1+d-s))) (hr : Row (p L s) r u)
    (hd : 0 ≤ D) (hw : ∀ q ∈ Icc r u, ‖W q‖ ≤ D) (he : ∀ j ∈ J, ‖f j‖ ≤ 1) :
    ‖pairedBlock Y Z (p L k) W (atFreq f) (carrier J a b) r u‖ ≤ 2*D*bandCost C L := by
  rcases lt_or_ge (s+0.02) (k+1-d) with hf|hf
  · have h₁ := high h h₀ hc hf hy (hyz.trans hz) g hr hd hw he
    have h₂ := high h h₀ hc hf (hy.trans hyz) hz g hr hd hw he
    rw [pairedBlock,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos _ _),
      div_le_iff₀ (pos _ _)]
    exact (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
  · refine (low h hc.pos hf hy hyz hz hl g hr hd hw he).trans ?_
    linarith only [mul_nonneg hd (bc_pos hc.pos h.lp).le]

end PrimeGaps.Free
