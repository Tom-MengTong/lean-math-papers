import PrimeGaps07998.Tube

/-!
# Integrable envelope on a whole neighbourhood

The price of replacing |F(y)| by a simultaneous bound on
[y-d,y+d] is exactly 2 d ∫ |F'|. There is no differentiability
assumption on the absolute value.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap Real

def envelope (F : 𝓢(ℝ, ℂ)) (d y : ℝ) :=
  ‖F y‖ + tube (SchwartzMap.derivCLM ℝ ℂ F) d y

theorem envelope_int (F : 𝓢(ℝ, ℂ)) (d : ℝ) : Integrable (envelope F d) :=
  F.integrable.norm.add (tube_int _ _)

theorem envelope_nonneg (F : 𝓢(ℝ, ℂ)) (d y : ℝ) : 0 ≤ envelope F d y :=
  add_nonneg (norm_nonneg _) (tube_nonneg _ _ _)

theorem envelope_moment (F : 𝓢(ℝ, ℂ)) {d : ℝ} (hd : d ≤ 1) (n : ℕ) :
    Integrable (fun y => ‖y‖^n * ‖freq (envelope F d) y‖) := by
  simp only [freq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg _ _ _)]
  simp only [envelope,mul_add]
  exact (F.integrable_pow_mul volume n).add (tube_moment _ hd _)

theorem envelope_mass (F : 𝓢(ℝ, ℂ)) {d : ℝ} (hd : 0 ≤ d) :
    (∫ y, envelope F d y) =
      (∫ y, ‖F y‖) + 2*d * ∫ y, ‖(SchwartzMap.derivCLM ℝ ℂ F) y‖ := by
  rw [← tube_mass _ hd]
  exact integral_add F.integrable.norm (tube_int _ _)

theorem tube_interval (G : 𝓢(ℝ, ℂ)) {d : ℝ} (hd : 0 ≤ d) (y : ℝ) :
    tube G d y = ∫ t in y-d..y+d, ‖G t‖ := by
  rw [tube,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hd)]
  rw [intervalIntegral.integral_comp_sub_left (fun t => ‖G t‖) y,sub_neg_eq_add]

theorem envelope_dominates (F : 𝓢(ℝ, ℂ)) {d x y : ℝ} (hxy : |x-y| ≤ d) :
    ‖F x‖ ≤ envelope F d y := by
  let G := SchwartzMap.derivCLM ℝ ℂ F
  have hd := (abs_nonneg _).trans hxy
  have hm := abs_le.mp hxy
  have diff (a b : ℝ) : (∫ t in a..b, G t) = F b - F a := by
    simp only [G,SchwartzMap.derivCLM_apply]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (F.smooth ⊤).differentiable (by simp) t) (G.continuous.intervalIntegrable a b)
  have bound {a b : ℝ} (ha : y-d ≤ a) (hab : a ≤ b) (hb : b ≤ y+d) :
      ‖F b - F a‖ ≤ tube G d y := by
    rw [← diff,tube_interval G hd]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_interval ha hab hb
        (Eventually.of_forall fun _ => norm_nonneg _) (G.continuous.norm.intervalIntegrable _ _))
  have h : ‖F x - F y‖ ≤ tube G d y := by
    rcases le_total x y with h | h
    · rw [norm_sub_rev]
      exact bound (by linarith) h (by linarith)
    · exact bound (by linarith) h (by linarith)
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le (F x) (F y)).trans h)

theorem choose_envelope (F : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (∫ y, envelope F d y) < (∫ y, ‖F y‖) + ε := by
  let B := ∫ y, ‖(SchwartzMap.derivCLM ℝ ℂ F) y‖
  have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  let d := min (ε / (2*(B+1))) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have hs := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp
    (show d ≤ ε / (2*(B+1)) from min_le_left _ _)
  refine ⟨d,hd,min_le_right _ _,?_⟩
  rw [envelope_mass _ hd.le]
  exact add_lt_add_right (show 2*d*B < ε by linarith) _

end PrimeGaps.Fourier
