import PrimeGaps07998.SaddleFormula

/-! Variation of the exact transformed real amplitude, including its
two support boundaries. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Real
variable {Q s t : ℝ}

theorem amplitude_small (hq : 0 < Q) (s : ℝ) :
    0 ≤ amplitude Q s ∧ amplitude Q s ≤ 2 := by
  unfold amplitude
  refine ⟨mul_nonneg (sqrt_nonneg _) (tent_nn _ _),?_⟩
  rcases le_total s (5*Q/2) with h|h
  · refine (mul_le_of_le_one_right (sqrt_nonneg _) (tent_le _ _)).trans ?_
    rw [sqrt_le_iff];exact ⟨by norm_num,by rw [div_le_iff₀ hq];linarith⟩
  · rw [tent_zero hq (.inr h),mul_zero];norm_num

theorem sqrt_lip (hs : 0 < s) (ht : 0 ≤ t) :
    |√s-√t| * √s ≤ |s-t| := by
  calc
    _ ≤ |√s-√t| * (√s+√t) := by gcongr; linarith [sqrt_nonneg t]
    _ = |(√s-√t)*(√s+√t)| := by have hz := abs_of_nonneg (show 0 ≤ √s+√t by positivity);rw [abs_mul,hz]
    _ = _ := by rw [mul_comm,← sq_sub_sq,sq_sqrt hs.le,sq_sqrt ht]

theorem amplitude_lip_right (hq : 0 < Q) (ht : 0 ≤ t) (he : tent Q s ≠ 0) :
    |amplitude Q s-amplitude Q t| ≤ 4*|s-t|/Q := by
  have hh : Q/2 < s ∧ s < 5*Q/2 := by
    constructor
    · by_contra! h; exact he (tent_zero hq (.inl h))
    · by_contra! h; exact he (tent_zero hq (.inr h))
  have hs : 0 < s := by linarith
  have h₀ : 1/2 ≤ √(s/Q) := by
    rw [le_sqrt (by norm_num) (by positivity),le_div_iff₀ hq];linarith
  have h₁ : √(s/Q) ≤ 2 := by
    rw [sqrt_le_iff]; exact ⟨by norm_num,by rw [div_le_iff₀ hq];linarith⟩
  have hw : |√(s/Q)-√(t/Q)| ≤ 2*(|s-t|/Q) := by
    have hh' := sqrt_lip (show 0 < s/Q by positivity) (show 0 ≤ t/Q by positivity)
    rw [← sub_div,abs_div,abs_of_pos hq] at hh'
    linarith only [hh',mul_le_mul_of_nonneg_left h₀ (abs_nonneg (√(s/Q)-√(t/Q)))]
  rw [show amplitude Q s - amplitude Q t =
    √(s/Q)*(tent Q s-tent Q t)+(√(s/Q)-√(t/Q))*tent Q t by unfold amplitude;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (tent_nn _ _)]
  exact (add_le_add (mul_le_mul h₁ (tent_lip hq _ _) (abs_nonneg _) (by norm_num))
    ((mul_le_of_le_one_right (abs_nonneg _) (tent_le _ _)).trans hw)).trans_eq (by ring)

theorem amplitude_lip (hq : 0 < Q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |amplitude Q s-amplitude Q t| ≤ 4*|s-t|/Q := by
  by_cases he : tent Q s = 0
  · by_cases hn : tent Q t = 0
    · rw [amplitude,amplitude,he,hn,mul_zero,mul_zero,sub_self,abs_zero];positivity
    rw [abs_sub_comm,abs_sub_comm s t]
    exact amplitude_lip_right hq hs hn
  exact amplitude_lip_right hq ht he

theorem amplitude_relative (hq : 0 < Q) (hs : 0 < s) (ht : 0 ≤ t) :
    |amplitude Q s-amplitude Q t| * s ≤ 20*|s-t| := by
  rcases le_total s (5*Q) with he|he
  · refine (mul_le_mul (amplitude_lip hq hs.le ht) he hs.le (by positivity)).trans_eq ?_
    field_simp;ring
  rcases le_total (5*Q/2) t with hn|hn
  · rw [amplitude,amplitude,tent_zero hq (.inr (by linarith : 5*Q/2 ≤ s)),
      tent_zero hq (.inr hn),mul_zero,mul_zero,sub_self,abs_zero,zero_mul];positivity
  have hh : |amplitude Q s-amplitude Q t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [amplitude_small hq s,amplitude_small hq t]
  exact (mul_le_mul_of_nonneg_right hh hs.le).trans (by linarith [le_abs_self (s-t)])

end PrimeGaps.Saddle
