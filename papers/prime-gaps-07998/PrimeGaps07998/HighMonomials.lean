import PrimeGaps07998.HighScales

/-! The four high-frequency expenditures after normalizing by K². -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

variable {L d s k Y : ℝ}

theorem zero_charge (L d s k : ℝ) :
    p L s ^ 2*p L (1+d-s)/(p L k*tiny L d s k) = p L (2-α) := by
  rw [tiny,ppow,pmul,pmul,pdiv]
  congr 1
  push_cast
  ring

theorem near_charge (h : Slice L d s k) (hr : baseR L d Y ≤ p L (2*d)) :
    p L s*baseR L d Y*p L (1+d-s)/(p L k*tiny L d s k) ≤ p L (2-α) := by
  have hk := pos L k
  have hn := pos L (1+d-s)
  have ht := tpos L d s k
  have hq := pos L s
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hq.le) hn.le) (by positivity)).trans ?_
  rw [tiny,pmul,pmul,pmul,pdiv]
  exact pmono h.lp.le (by linarith [h.hd.dhi,h.hd.slo])

theorem stationary₁ (h : Slice L d s k) :
    p L s*p L (1+d-s)^2*p L α^2*p L (s/6)^2 ≤ p L (2-α) := by
  simp only [ppow,pmul]
  apply pmono h.lp.le
  push_cast
  have := h.hd.second
  unfold α
  linarith

theorem stationary₂ (h : Slice L d s k) :
    p L s*p L (1+d-s)^2*p L α^2*p L (s/6)^4/p L ((1+2*d-α-s)/4) ≤ p L (2-α) := by
  simp only [ppow,pmul,pdiv]
  apply pmono h.lp.le
  push_cast
  have := h.hd.first
  unfold α
  linarith

theorem far_charge (h : Slice L d s k) {C : ℝ} (hc : 0 < C) :
    Strips.price C (16*p L α) (p L (s/6)) (apex L d s)*p L s*p L (1+d-s)^2 ≤
      8704000000000*(1+C)*p L (2-α) := by
  have hv := pos L ((1+2*d-α-s)/4)
  let A := p L s*p L (1+d-s)^2*p L α^2
  calc
    _ = 512000000000*(1+C)*(A*p L (s/6)^2 + 16*(A*p L (s/6)^4/p L ((1+2*d-α-s)/4))) := by
      unfold A Strips.price apex
      field_simp
      ring
    _ ≤ 512000000000*(1+C)*(p L (2-α)+16*p L (2-α)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (stationary₁ h)
        (mul_le_mul_of_nonneg_left (stationary₂ h) (by norm_num))) (by positivity)
    _ = _ := by ring

end PrimeGaps.Free
