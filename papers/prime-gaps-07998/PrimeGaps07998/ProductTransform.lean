import PrimeGaps07998.PositiveKernel
import PrimeGaps07998.Envelope

/-! Multiplication by the Fourier transform of an envelope, with both
signs and the factor 2π matched to the transform in the explicit formula. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Complex Set
open scoped FourierTransform SchwartzMap Real ContDiff

def productTest (k : ℝ → ℂ) (g : ℝ → ℝ) (x : ℝ) := k x * 𝓕 (freq g) x

theorem wave_shift (t x y : ℝ) : wave (-x) y * wave t x = wave (t-y) x := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem product_ft {k : ℝ → ℂ} {g : ℝ → ℝ} (hk : Integrable k) (hg : Integrable g)
    (t : ℝ) : ft (productTest k g) t = ∫ v, ft k v * ↑(g (t-v)) := by
  let h (x y : ℝ) := k x * (g y:ℂ) * (wave (-x) y * wave t x)
  have hh : Integrable (Function.uncurry h) (volume.prod volume) := by
    have hb := hk.mul_prod (hg.ofReal (𝕜 := ℂ))
    have hc : Continuous (fun z : ℝ × ℝ => wave (-z.1) z.2 * wave t z.1) := by
      unfold wave
      fun_prop
    apply hb.mono (hb.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards with z
    simp
  calc
    _ = ∫ x, ∫ y, h x y := by
      change (∫ x, productTest k g x * wave t x) = _
      apply integral_congr_ae
      filter_upwards with x
      rw [productTest,show 𝓕 (freq g) x = ft (freq g) (-x) by rw [ft_eq,neg_neg]]
      change k x * (∫ y, (g y:ℂ) * wave (-x) y) * wave t x = _
      rw [← integral_const_mul,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      simp only [h,mul_assoc]
    _ = ∫ y, ∫ x, h x y := integral_integral_swap hh
    _ = ∫ y, ft k (t-y) * ↑(g y) := by
      apply integral_congr_ae
      filter_upwards with y
      change _ = (∫ x, k x * wave (t-y) x) * ↑(g y)
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      unfold h
      rw [wave_shift]
      ring
    _ = _ := by
      rw [← integral_neg_eq_self (fun y : ℝ => ft k (t-y) * ↑(g y)) volume]
      rw [← integral_add_right_eq_self (fun v : ℝ => ft k v * ↑(g (t-v))) t]
      simp only [sub_neg_eq_add,add_comm t,
        show ∀ v : ℝ, t-(v+t) = -v by intro v; ring]

theorem product_compact {k : ℝ → ℂ} (hk : HasCompactSupport k) (g : ℝ → ℝ) :
    HasCompactSupport (productTest k g) := hk.mul_right

theorem product_smooth {k : ℝ → ℂ} (hk : ContDiff ℝ ∞ k) (F : 𝓢(ℝ, ℂ))
    {d : ℝ} (hd : d ≤ 1) :
    ContDiff ℝ ∞ (productTest k (envelope F d)) :=
  hk.mul (Real.contDiff_fourier fun n _ => envelope_moment F hd n)

theorem product_zero (k : ℝ → ℂ) (g : ℝ → ℝ) :
    productTest k g 0 = k 0 * ↑(∫ y, g y) := by
  rw [productTest,← ft_at_zero,ft_eq,neg_zero]

end PrimeGaps.Fourier
