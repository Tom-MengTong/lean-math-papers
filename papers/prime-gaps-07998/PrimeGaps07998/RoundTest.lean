import PrimeGaps07998.Mollifier
import PrimeGaps07998.Reduction

/-! Approximate the actual polygon by even, real, smooth tests supported
in the same fixed compact interval. The denominator and Fourier bound are
both for the single test constructed for the given tolerance. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open MeasureTheory Set
open scoped ContDiff

structure RegularTest (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  even : Function.Even w
  vanishes : ∀ x, 6 ≤ |x| → w x = 0

theorem RegularTest.compact {w : ℝ → ℝ} (h : RegularTest w) : HasCompactSupport w := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -6) (b := 6))
  intro x hx
  exact h.vanishes x (le_of_not_ge fun he => hx (abs_le.mp he))

namespace Fourier

theorem witness_end (x : ℝ) (hx : 5 ≤ |x|) : witness x = 0 := by
  rw [witness,polygon,spline_end,mul_zero]
  rw [size_nodes,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem witness_even : Function.Even witness := by
  intro t
  simp only [witness, polygon, abs_neg]

theorem smooth_regular (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ 1) :
    RegularTest (smooth φ witness) := by
  refine ⟨smooth_diff φ (polygon_continuous nodes), smooth_even φ witness_even, ?_⟩
  intro x hx
  have he : (smooth φ witness) x = witness x := by
    apply φ.normed_convolution_eq_right
    intro y hy
    have hh : |y-x| < 1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hy
      exact hy.trans_le hφ
    have ha := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at ha
    rw [witness_end y (by linarith),witness_end x (by linarith)]
  rw [he,witness_end x (by linarith)]

theorem wing_short {w : ℝ → ℝ} (he : Function.Even w)
    (hz : ∀ x, 6 ≤ |x| → w x = 0) :
    (data w).wing = 2 * ∫ t in (1:ℝ)..6, max (w t) 0 := by
  have hw (x : ℝ) : w |x| = w x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,he]
  have hh := fold_tail (fun x => max (w x) 0)
  simp only [hw] at hh
  rw [truncate (show (1:ℝ) ≤ 6 by norm_num) _ (by
    intro x hx
    rw [hz _ (hx.trans (le_abs_self _)),max_self])] at hh
  exact hh

theorem wing_close {w : ℝ → ℝ} (hw : RegularTest w) {δ : ℝ}
    (h : ∀ x, dist (w x) (witness x) ≤ δ) :
    (data w).wing ≤ (data witness).wing + 10 * δ := by
  rw [wing_short hw.even hw.vanishes, wing_short witness_even
    (fun x hx => witness_end x (by linarith))]
  have hi : Continuous (fun x => max (w x) 0) := hw.smooth.continuous.max continuous_const
  have hj : Continuous (fun x => max (witness x) 0) :=
    (polygon_continuous nodes).max continuous_const
  have hm : (∫ t in (1:ℝ)..6, max (w t) 0) ≤
      ∫ t in (1:ℝ)..6, max (witness t) 0 + δ := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hi.intervalIntegrable _ _) ((hj.add continuous_const).intervalIntegrable _ _)
    intro x _
    have hx := h x
    rw [Real.dist_eq] at hx
    have hr := (abs_le.mp hx).2
    have hd := (abs_nonneg _).trans hx
    change max (w x) 0 ≤ max (witness x) 0 + δ
    apply max_le <;> linarith [le_max_left (witness x) 0,le_max_right (witness x) 0]
  rw [intervalIntegral.integral_add (hj.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at hm
  linarith only [hm]

theorem round_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ → ℝ, RegularTest w ∧ (data w).value = (data witness).value ∧
      (data witness).denom - ε ≤ (data w).denom ∧ (data w).norm ≤ (data witness).norm := by
  have hc : Continuous witness := polygon_continuous nodes
  have hu := (polygon_compact nodes).uniformContinuous_of_continuous hc
  have hf : Integrable witness := hc.integrable_of_hasCompactSupport (polygon_compact nodes)
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuous_iff.mp hu (ε/40) (by positivity)
  let d := min r 1
  have hd : 0 < d := lt_min hr zero_lt_one
  let φ : ContDiffBump (0:ℝ) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  have hs := smooth_regular φ (min_le_right _ _)
  have hm (x : ℝ) : dist (smooth φ witness x) (witness x) ≤ ε/40 := by
    apply φ.dist_normed_convolution_le hf.aestronglyMeasurable
    exact fun _ hy => (hr' (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left r 1))).le
  have hv := smooth_value φ hf
  refine ⟨_,hs,hv,?_,smooth_norm φ hf (integrable_polygon_transform nodes)⟩
  rw [TestData.denom,TestData.denom,hv]
  linarith only [wing_close hs hm,hε]

theorem approximation (h : ∀ w, RegularTest w → SmoothEstimates w) :
    Approximation (data witness) := by
  intro ε hε
  obtain ⟨w,hw,_,hd,hn⟩ := round_witness hε
  exact ⟨w,h w hw,hd,hn.trans (le_add_of_nonneg_right hε.le)⟩

end Fourier
end PrimeGaps
