import PrimeGaps07998.SaddleAmplitude
import PrimeGaps07998.LineVariation

/-! Relative variation of the overlap of two frequency cells times
the amplitude at a moving saddle point. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Saddle Lines.Line
variable {c x y Q b : ℝ}

def cut (c x : ℝ) := max (1-c*|x|) 0
def joint (c Q b x : ℝ) : ℂ := ↑(cut c x * amplitude Q (√(b*x)))

theorem cut_nn (c x : ℝ) : 0 ≤ cut c x := le_max_right _ _
theorem cut_le (hc : 0 ≤ c) (x : ℝ) : cut c x ≤ 1 :=
  max_le (sub_le_self _ (mul_nonneg hc (abs_nonneg _))) zero_le_one

theorem cut_relative (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    |cut c x-cut c y| * x ≤ 2*|x-y| := by
  have h : |cut c x-cut c y| ≤ c*|x-y| := by
    unfold cut
    rw [abs_of_pos hx,abs_of_pos hy]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show 1-c*x-(1-c*y) = -(c*(x-y)) by ring,abs_neg,abs_mul,abs_of_pos hc]
  rcases le_total (c*x) 2 with h₁|h₁
  · refine (mul_le_mul_of_nonneg_right h hx.le).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have he : cut c x = 0 := by unfold cut; rw [abs_of_pos hx,max_eq_right (by linarith : 1-c*x ≤ 0)]
  rw [he,zero_sub,abs_neg,abs_of_nonneg (cut_nn _ _)]
  rcases le_total 1 (c*y) with h₂|h₂
  · rw [cut,abs_of_pos hy,max_eq_right (by linarith : 1-c*y ≤ 0),zero_mul];positivity
  have hh : 2*y ≤ x := (mul_le_mul_iff_of_pos_left hc).mp (by linarith)
  exact (mul_le_of_le_one_left hx.le (cut_le hc.le y)).trans (by linarith [le_abs_self (x-y)])

theorem composition (hq : 0 < Q) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    |amplitude Q (√(b*x))-amplitude Q (√(b*y))| * x ≤ 20*|x-y| := by
  have hh := amplitude_relative hq (sqrt_pos.mpr (mul_pos hb hx)) (sqrt_nonneg (b*y))
  have hl := mul_le_mul_of_nonneg_right hh (sqrt_nonneg (b*x))
  rw [mul_assoc,← sq,sq_sqrt (by positivity)] at hl
  have ht := sqrt_lip (mul_pos hb hx) (mul_pos hb hy).le
  rw [← mul_sub,abs_mul,abs_of_pos hb] at ht
  apply (mul_le_mul_iff_of_pos_left hb).mp
  linarith only [hl,ht]

theorem joint_weight (hc : 0 < c) (hq : 0 < Q) (hb : 0 < b) : Weight (joint c Q b) := by
  constructor
  · intro x hx
    have ha := amplitude_small hq (√(b*x))
    rw [joint,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cut_nn _ _) ha.1)]
    exact (mul_le_of_le_one_left ha.1 (cut_le hc.le x)).trans ha.2
  · intro x y hx hy
    have he : cut c x * amplitude Q (√(b*x)) - cut c y * amplitude Q (√(b*y)) =
        cut c x*(amplitude Q (√(b*x))-amplitude Q (√(b*y)))+
        (cut c x-cut c y)*amplitude Q (√(b*y)) := by ring
    rw [joint,joint,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,he]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hx.le).trans ?_
    have ha := amplitude_small hq (√(b*y))
    rw [abs_mul,abs_mul,abs_of_nonneg (cut_nn _ _),abs_of_nonneg ha.1]
    have hm := mul_le_of_le_one_left (abs_nonneg (amplitude Q (√(b*x))-amplitude Q (√(b*y))))
      (cut_le hc.le x)
    have ht := mul_le_mul_of_nonneg_left ha.2 (abs_nonneg (cut c x-cut c y))
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hm ht) hx.le,
      composition hq hb hx hy,cut_relative hc hx hy,abs_nonneg (x-y)]

end PrimeGaps.Strips
