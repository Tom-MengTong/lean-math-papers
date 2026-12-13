import PrimeGaps07998.PowerScales

/-! The common frequency and sign are retained on the entire low path. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

variable {L d s k : ℝ}

theorem lowA (h : Slice L d s k) (hf : k+1-d ≤ s+0.02) :
    (p L (k+1-d)/exp L)^2 * (p L s ^ 2*p L (1+d-s)/(p L k*1)) ≤ p L (2-α) := by
  rw [mul_one,← pe L]
  simp only [pdiv,ppow,pmul]
  apply pmono h.lp.le
  push_cast
  unfold α
  linarith [h.hd.shi]

theorem lowB (h : Slice L d s k) (hf : k+1-d ≤ s+0.02) :
    (p L (k+1-d)/exp L)^2 * (p L s*p L (1+d-s))^2 *
      (√(p L (k+1-d)*1)/p L s) ≤ p L (2-α) := by
  rw [mul_one,← pe L]
  simp only [psqrt,pdiv,ppow,pmul]
  apply pmono h.lp.le
  push_cast
  unfold α
  linarith [h.hd.slo,h.hd.shi,h.hd.dhi]

theorem lowC (h : Slice L d s k) (hf : k+1-d ≤ s+0.02) :
    (p L (k+1-d)/exp L)^2 * (p L s*p L (1+d-s))^2 *
      (1/√(p L (k+1-d)*1)) ≤ p L (2-α) := by
  rw [mul_one,← pe L,← mul_div_assoc,mul_one]
  simp only [psqrt,pdiv,ppow,pmul]
  apply pmono h.lp.le
  push_cast
  unfold α
  linarith [h.hd.shi,h.hd.dhi]

theorem low_square (h : Slice L d s k) (hf : k+1-d ≤ s+0.02) :
    (p L (k+1-d)/exp L)^2 *
    Ratios.square (p L k) (p L (1+d-s)) (p L s) (p L (k+1-d)) 1 ≤
      5*L*p L (2-α) := by
  have hx : 0 ≤ 1+log (2*p L k) := by
    linarith [log_nonneg (show 1 ≤ 2*p L k by linarith [h.kn])]
  have hp := pos L (2-α)
  have ha := mul_le_mul (lowA h hf) h.logk hx hp.le
  unfold Ratios.square
  linarith only [ha,lowB h hf,lowC h hf,mul_le_mul_of_nonneg_right h.hl hp.le]

end PrimeGaps.Free
