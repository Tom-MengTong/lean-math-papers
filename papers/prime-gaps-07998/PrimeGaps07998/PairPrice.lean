import PrimeGaps07998.BlockedPairs

/-! A uniform cost over the full path between the two endpoints.
F = K M^2/(AR), and Fw is the largest effective frequency in a bin. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Real

def square (K R A F w : ℝ) :=
  A^2*R/(K*w)*(1+log (2*K)) + (A*R)^2*(√(F*w)/A + 1/√(F*w))
def price (K R A F w : ℝ) := 1000 * √(square K R A F w)

variable {K R A F w Γ D : ℝ}

theorem tail_price (ha : 0 < A) (hg : 0 < Γ) (hd : 0 < D) (hw : 0 < w)
    (hf : 0 < F) (hl : F*w ≤ Γ*D) (hu : Γ*D ≤ 9*(F*w)) :
    tail A Γ D ≤ 8640*D*(√(F*w) + A/√(F*w)) := by
  have h3 : √(9:ℝ) = 3 := by rw [show (9:ℝ) = 3^2 by norm_num,sqrt_sq (by norm_num)]
  have hh := sqrt_le_sqrt hu
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 9),h3] at hh
  have hs := sqrt_le_sqrt hl
  calc
    _ = 2880*D*(√(Γ*D)+A/√(Γ*D)) := by
      unfold tail
      rw [sqrt_mul hg.le]
      field_simp
      ring_nf
      rw [sq_sqrt hd.le]
    _ ≤ 2880*D*(3*√(F*w)+A/√(F*w)) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ D*(A/√(F*w)) by positivity]

theorem square_pos (hk : 1 ≤ K) (hr : 0 < R) (ha : 0 < A) (hf : 0 < F) (hw : 0 < w) :
    0 < square K R A F w := by
  have hl : 0 ≤ log (2*K) := log_nonneg (by linarith)
  unfold square;positivity

theorem price_nonneg (K R A F w : ℝ) : 0 ≤ price K R A F w := by
  unfold price;positivity

theorem total_price (hk : 1 ≤ K) (hr : 0 < R) (ha : 0 < A) (hw : 0 < w)
    (hf : 0 < F) (hg : 0 < Γ) (hl : F/2 ≤ Γ*(K*R)) (hu : Γ*(K*R) ≤ 2*F) :
    (6*A/w)*total K R A Γ w ≤ (K*price K R A F w)^2 := by
  have hlog : 0 ≤ log (2*K) := log_nonneg (by linarith)
  have hp := square_pos hk hr ha hf hw
  have h₁ : F*w ≤ Γ*(4*w*(K*R)) := by
    linarith only [mul_le_mul_of_nonneg_right hl hw.le,mul_pos hf hw]
  have h₂ : Γ*(4*w*(K*R)) ≤ 9*(F*w) := by
    linarith only [mul_le_mul_of_nonneg_right hu hw.le,mul_pos hf hw]
  have ht := tail_price ha hg (by positivity) hw hf h₁ h₂
  rw [price,mul_pow,mul_pow,sq_sqrt hp.le,square,total]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*(K*R))) _) (by positivity)) ?_
  let X := A^2*R/(K*w)*(1+log (2*K))
  let Y := (A*R)^2*(√(F*w)/A + 1/√(F*w))
  have hx : 0 ≤ K^2 * X := by unfold X;positivity
  have hy : 0 ≤ K^2 * Y := by unfold Y;positivity
  calc
    _ = K^2*(144*X + 829440*Y) := by unfold X Y;field_simp;ring
    _ ≤ _ := by unfold X Y at *;linarith only [hx,hy]

end PrimeGaps.Ratios
