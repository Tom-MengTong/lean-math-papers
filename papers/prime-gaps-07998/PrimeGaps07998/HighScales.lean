import PrimeGaps07998.PowerScales

/-! Quantitative margins on the moving determinant scales, on the original interval. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

def tiny (L d s k : ℝ) := p L (α+s-(k+1-d))
def apex (L d s : ℝ) := p L ((1+2*d-α-s)/4)/16
def baseR (L d Y : ℝ) := p L (2*(1+d))/(128*Y)

variable {L d s k c C Y : ℝ}

theorem tpos (L d s k : ℝ) : 0 < tiny L d s k := pos _ _
theorem vpos (L d s : ℝ) : 0 < apex L d s := div_pos (pos _ _) (by norm_num)

theorem baseR_bounds (L d : ℝ) (hy : exp L ^ 2/2 ≤ Y) (hz : Y ≤ 2*exp L ^ 2) :
    p L (2*d)/256 ≤ baseR L d Y ∧ baseR L d Y ≤ p L (2*d) := by
  have hp : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have he : p L (2*(1+d)) = exp L ^ 2 * p L (2*d) := by
    rw [← pe L,ppow,pmul]
    congr 1
    push_cast
    ring
  have hn := pos L (2*d)
  rw [baseR,he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hz hn.le]
  · linarith only [mul_le_mul_of_nonneg_right hy hn.le,mul_pos hn hp]

theorem mass_eq (L d s : ℝ) :
    p L s ^ 2 * p L (1+d-s) ^ 2 = p L (2*(1+d)) := by
  rw [ppow,ppow,pmul]
  congr 1
  push_cast
  ring

theorem small_tiny (h : Slice L d s k) (h₀ : Basic L c)
    (hf : s+0.02 < k+1-d) :
    16*tiny L d s k ≤ c := by
  apply le_of_mul_le_mul_right _ (pos L 0.01)
  rw [mul_assoc,tiny,pmul]
  refine (mul_le_of_le_one_right (by norm_num) ?_).trans h₀.room
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by unfold α;linarith) h.lp.le

theorem zone_ok (h : Slice L d s k) (h₀ : Basic L c) :
    Zone (p L (s/6)) (p L s) (16*p L α) := by
  have hs := h.hd.slo
  have ha := pone h.lp.le (show 0 ≤ α by norm_num [α])
  refine ⟨by linarith [h₀.scale,pmono h.lp.le (by linarith : 0.01 ≤ s/6)],?_,by linarith,?_⟩
  · rw [ppow]
    congr 1
    push_cast
    ring
  · have he := mul_le_mul_of_nonneg_right h₀.scale (pos L α).le
    rw [ppow]
    rw [pmul] at he
    push_cast
    linarith only [he,pmono h.lp.le (by unfold α;linarith : 0.01 + α ≤ 2*(s/6))]

theorem roomR (h : Slice L d s k) (h₀ : Basic L c) (hr : p L (2*d)/256 ≤ baseR L d Y) :
    p L k ≤ baseR L d Y ∧ 4 ≤ p L (1+d-s)*baseR L d Y / p L k ∧
      2*apex L d s ^ 2 ≤ √(p L (1+d-s)*baseR L d Y / p L k) := by
  have hd := h.hd.dlo
  have hs := h.hd.shi
  have hk := h.k1
  have hN := pos L (1+d-s)
  have hK := pos L k
  have h₁ : 256 * p L k ≤ p L (2*d) := by
    refine (mul_le_mul_of_nonneg_right (show 256 ≤ p L 0.01 by linarith [h₀.scale]) hK.le).trans ?_
    rw [pmul]
    apply pmono h.lp.le
    unfold α at hk
    linarith
  have h₂ : p L (1+2*d-α-s) / 256 ≤ p L (1+d-s)*baseR L d Y / p L k := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hN.le) hK.le)
    rw [← mul_div_assoc,div_right_comm,pmul,pdiv]
    exact div_le_div_of_nonneg_right (pmono h.lp.le (by linarith)) (by norm_num)
  refine ⟨by linarith,le_trans ?_ h₂,le_trans ?_ (sqrt_le_sqrt h₂)⟩
  · have he : 0.01 ≤ 1+2*d-α-s := by unfold α;linarith
    linarith [h₀.scale,pmono h.lp.le he]
  · rw [le_sqrt (by positivity) (by have := pos L (1+2*d-α-s);positivity),apex,div_pow,
      mul_pow,div_pow,← pow_mul,ppow]
    push_cast
    rw [show 4*((1+2*d-α-s)/4) = 1+2*d-α-s by ring]
    linarith [pos L (1+2*d-α-s)]

end PrimeGaps.Free
