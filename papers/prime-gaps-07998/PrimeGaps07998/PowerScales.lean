import PrimeGaps07998.ExponentBudget
import PrimeGaps07998.Subpower
import PrimeGaps07998.WindowBound
import PrimeGaps07998.PairedBlock

/-! The length variables in the free coordinate estimate. Every exponent
is referred to the same logarithm L, including the dyadic edge blocks. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Filter

def p (L a : ℝ) := exp (a*L)
theorem pos (L a : ℝ) : 0 < p L a := exp_pos _
theorem pmul (L a b : ℝ) : p L a * p L b = p L (a+b) := by
  simp [p,add_mul,exp_add]
theorem pdiv (L a b : ℝ) : p L a / p L b = p L (a-b) := by
  simp [p,sub_mul,exp_sub]
theorem ppow (L a : ℝ) (m : ℕ) : p L a ^ m = p L (m*a) := by
  simp [p, mul_assoc,exp_nat_mul]
theorem psqrt (L a : ℝ) : √(p L a) = p L (a/2) := by
  rw [← sq_eq_sq₀ (sqrt_nonneg _) (pos _ _).le,sq_sqrt (pos _ _).le,ppow]
  congr 1
  push_cast
  ring
theorem pmono {L a b : ℝ} (hl : 0 ≤ L) (h : a ≤ b) : p L a ≤ p L b :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hl)
theorem pone {L a : ℝ} (hl : 0 ≤ L) (h : 0 ≤ a) : 1 ≤ p L a :=
  one_le_exp_iff.mpr (mul_nonneg h hl)
theorem plog (L a : ℝ) : log (p L a) = a*L := log_exp _
theorem pe (L : ℝ) : p L 1 = exp L := by simp [p]
theorem pobtain {L X : ℝ} (hl : 0 < L) (h : 0 < X) : p L (log X/L) = X := by
  rw [p,div_mul_cancel₀ _ hl.ne',exp_log h]

structure Basic (L c : ℝ) : Prop where
  big : 1 ≤ L
  scale : 16000 ≤ p L 0.01
  room : 16 ≤ c * p L 0.01

theorem basic {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, Basic L c := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    power_absorb 0 (show (0:ℝ) < 0.01 by norm_num) zero_lt_one 16000,
    power_absorb 0 (show (0:ℝ) < 0.01 by norm_num) hc 16] with L hl h₁ h₂
  exact ⟨hl,by simpa [p] using h₁,by simpa [p] using h₂⟩

structure Slice (L d s k : ℝ) : Prop where
  hl : 1 ≤ L
  hd : Grouping.Range d s
  k0 : 0 ≤ k
  k1 : k ≤ d+α

variable {L d s k : ℝ}

namespace Slice
variable (h : Slice L d s k)
include h
theorem lp : 0 < L := zero_lt_one.trans_le h.hl
theorem kn : 1 ≤ p L k := pone h.lp.le h.k0
theorem qn : 1 ≤ p L s := pone h.lp.le (by linarith [h.hd.slo])
theorem nn : 1 ≤ p L (1+d-s) := pone h.lp.le (by linarith [h.hd.dlo,h.hd.shi])
theorem logk : 1+log (2*p L k) ≤ 3*L := by
  have hk : k ≤ 1 := by have := h.k1;unfold α at this;linarith [h.hd.dhi]
  rw [log_mul (by norm_num) (pos _ _).ne',plog]
  linarith [h.hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right hk h.lp.le]
omit h in
theorem scale_eq (L d s k : ℝ) :
    Ratios.scale (exp L) (p L k) (p L (1+d-s)) (p L s) = p L (k+1-d) := by
  rw [Ratios.scale,← pe L,ppow,pmul,pmul,pdiv]
  congr 1
  push_cast
  ring

end Slice
end PrimeGaps.Free
