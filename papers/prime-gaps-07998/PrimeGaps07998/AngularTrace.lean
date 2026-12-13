import PrimeGaps07998.AngularWeight

/-!
# The archimedean inequality is used only after recombining the polynomial

Termwise replacement of the gamma weight need not have the right sign.
The sum with all ordered pairs is a nonnegative density on the real axis.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open MeasureTheory Finset Complex Filter
open scoped Real

def traceDensity (N : ℕ) (a : Column) (m : ℝ → ℂ) (g : ℝ → ℝ) (t : ℝ) :=
  pairTerms N a (fun d e => weighted (translate m (shiftLog d e)) g t)

theorem trace_density_eq (N : ℕ) (a : Column) (m : ℝ → ℂ) (g : ℝ → ℝ) (t : ℝ) :
    traceDensity N a m g t = weighted m g t * ↑(‖polynomial N a t‖^2) := by
  rw [← normSq_eq_norm_sq,← mul_conj,← polynomial_neg]
  symm
  unfold polynomial traceDensity pairTerms
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [weighted,weighted,rt,rt,transform_translate,shiftLog,ofReal_sub]
  rw [show -I*(t:ℂ)*(↑(Real.log d)-↑(Real.log e)) =
    -I*(t:ℂ)*↑(Real.log d)+ -I*↑(-t)*↑(Real.log e) by rw [ofReal_neg]; ring,exp_add]
  unfold amp
  ring

theorem trace_integral {m : ℝ → ℂ} {g : ℝ → ℝ}
    (hi : ∀ q : ℝ, Integrable (weighted (translate m q) g))
    (N : ℕ) (a : Column) :
    Integrable (traceDensity N a m g) ∧
      (twoPi:ℂ)⁻¹ * (∫ t, traceDensity N a m g t) =
      pairTerms N a (fun d e => angular (translate m (shiftLog d e)) g) := by
  have he (d e : ℕ) := (hi (shiftLog d e)).const_mul (amp a d * amp a e)
  have hd (d : ℕ) := integrable_finsetSum (Icc 1 N) (fun e _ => he d e)
  constructor
  · exact integrable_finsetSum (Icc 1 N) (fun d _ => hd d)
  · unfold traceDensity pairTerms
    rw [integral_finsetSum _ (fun d _ => hd d),mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [integral_finsetSum _ (fun e _ => he d e),mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [angular,integral_const_mul]
    ring

theorem angular_mono {m : ℝ → ℂ} {g u : ℝ → ℝ}
    (hi : ∀ q : ℝ, Integrable (weighted (translate m q) g))
    (hj : ∀ q : ℝ, Integrable (weighted (translate m q) u))
    (hb : ∀ t, g t ≤ u t) (hp : ∀ t, 0 ≤ (rt m t).re) (N : ℕ) (a : Column) :
    (pairTerms N a (fun d e => angular (translate m (shiftLog d e)) g)).re ≤
    (pairTerms N a (fun d e => angular (translate m (shiftLog d e)) u)).re := by
  obtain ⟨ig,eg⟩ := trace_integral hi N a
  obtain ⟨iu,eu⟩ := trace_integral hj N a
  rw [← eg,← eu,← ofReal_inv]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr twoPi_pos.le)
  have hg : (∫ t, traceDensity N a m g t).re = ∫ t, (traceDensity N a m g t).re :=
    (integral_re ig).symm
  have hu : (∫ t, traceDensity N a m u t).re = ∫ t, (traceDensity N a m u t).re :=
    (integral_re iu).symm
  rw [hg,hu]
  refine integral_mono ?_ ?_ ?_
  · exact ig.re
  · exact iu.re
  intro t
  simp only [trace_density_eq,weighted,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb t) (hp t)) (sq_nonneg _)

end PrimeGaps
