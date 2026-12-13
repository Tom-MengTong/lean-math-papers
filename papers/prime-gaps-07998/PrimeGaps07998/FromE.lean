import PrimeGaps07998.ToV
import PrimeGaps07998.ToE
import PrimeGaps07998.ClipMoment
import PrimeGaps07998.StripShift

/-! The two orientations out of E. In the E→V estimate the real
lower rim is charged; in E→E the cap survives inside the slab integral. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair

variable {J : ℕ} {L : ℝ}

theorem T_EV (s : Grid J (3/100) (17/100)) (t : Grid J 0 b) (hL : 10^9 ≤ L) :
    slab (fun x => b-x) - (7/(J:ℝ) + 228/L) ≤ pairT s t L (rangeE L) (rangeV L) := by
  have hl : 0 < L := by linarith
  have hb : b ≤ 1 := by norm_num [b,β,c]
  have hf : StripTest (fun x => b-x) :=
    ⟨by fun_prop,fun x hx => abs_le.mpr ⟨by linarith only [hx.2],by linarith only [hb,hx.1]⟩⟩
  refine strip_shift s t hL hf ?_ ?_
  · intro y hy
    have hh := mid_ok.left.trans hy.1
    have h := (abs_le.mp (linear_mass hL hh (wide_ge hh) (wide_le_b hy.2)
      full_ok.order hb)).1
    unfold sliceE rangeE
    linarith only [h]
  intro y z hy hyz hz hw k hk
  have hv : Slice y z := ⟨mid_ok.left.trans hy,hyz,hz.trans mid_ok.right⟩
  have hc := (mem_band hl).mp hk
  have hp := sub_nonneg.mpr hyz
  by_cases h : scale L k ≤ z
  · rw [rim,ite_eq_left h,mul_one]
    have h1 := V_positive t hl hyz hc.1
    have h2 : b-scale L k - (3/(J:ℝ) + 80/L) ≤ 1 := by
      linarith only [hc.2.1,hv.left,hb,show 0 ≤ 3/(J:ℝ)+80/L by positivity]
    exact (mul_le_of_le_one_right hp h2).trans (le_add_of_nonneg_left h1)
  rw [rim,ite_eq_right h,mul_zero,add_zero]
  refine le_trans ?_ (EV_interior t hl hv hc.1 (lt_of_not_ge h))
  rw [show (3:ℝ)/J = 2/J + 1/J by ring]
  linarith only [mul_le_mul_of_nonneg_left hw hp]

theorem T_EE (s : Grid J (3/100) (17/100)) (hL : 10^9 ≤ L) :
    -slab (fun x => max (17/100-x) 0) - (7/(J:ℝ) + 228/L) ≤
      pairT s s L (rangeE L) (rangeE L) := by
  have hl : 0 < L := by linarith
  have hf : StripTest (fun x => -capE x) := by
    refine ⟨by unfold capE; fun_prop,fun x hx => ?_⟩
    rw [abs_neg,capE,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hx.1]) (by norm_num)
  have hs : -slab (fun x => max (17/100-x) 0) = slab (fun x => -capE x) := by
    simp only [slab,capE,intervalIntegral.integral_neg]
  rw [hs]
  refine strip_shift s s hL hf ?_ ?_
  · intro y hy
    have h := (abs_le.mp (cap_mass hL (mid_ok.left.trans hy.1) hy.2)).2
    simp only [sliceE,capE,intervalIntegral.integral_neg,mul_neg,sum_neg_distrib]
    linarith only [h]
  intro y z _ hyz _ hw k hk
  have h1 := EE_member s hl hyz ((mem_band hl).mp hk).1
  have h2 : 0 ≤ rim L z k := by unfold rim; split <;> norm_num
  have h3 := sub_nonneg.mpr hyz
  have h4 : z-y ≤ 3/(J:ℝ) := hw.trans
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  linarith only [h1,mul_nonneg h3 h2,mul_le_mul_of_nonneg_left h4 h3]

end PrimeGaps.Mesh
