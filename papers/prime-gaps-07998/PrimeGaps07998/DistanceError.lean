import PrimeGaps07998.FejerBounds
import PrimeGaps07998.FejerPrimitive
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The exact sawtooth error on the nearer side of a discontinuity.
We use two derivative comparisons instead of invoking Fourier convergence. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Real Osc

variable {t : ℝ} {J : ℕ}

theorem mono_on {f u : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (u x) x)
    (hp : ∀ x ∈ Set.Icc a b, 0 ≤ u x) (hab : a ≤ b) : f a ≤ f b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f:=f) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x (interior_subset hx)).deriv.symm ▸ hp x (interior_subset hx))
  exact hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

theorem falling (hj : 0 < J) {x y : ℝ} (hxy : x ≤ y) : error J y ≤ error J x := by
  have he := mono_on (f:=fun t => -error J t) (u:=fun t => - - F J t)
    (fun t _ => (error_deriv hj t).neg) (fun t _ => by simpa only [neg_neg] using F_nonneg J t) hxy
  exact neg_le_neg_iff.mp he

theorem first_half (hj : 0 < J) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    0 ≤ error J t ∧ error J t ≤ 1/2 := by
  exact ⟨(at_half J).symm.le.trans (falling hj hu),(falling hj ht).trans_eq (at_zero _)⟩

theorem first_half_away (hj : 0 < J) (ht : 0 < t) (hu : t ≤ 1/2) :
    error J t ≤ 16 / J / t := by
  let f := fun u : ℝ => error J u - 16/J/u
  let g := fun u : ℝ => -F J u + 16/J/u^2
  have he : ∀ x ∈ Set.Icc t (1/2), HasDerivAt f (g x) x := by
    intro x hx
    have hp := ht.trans_le hx.1
    have h1 := (hasDerivAt_const x ((16:ℝ)/J)).fun_div (hasDerivAt_id' x) hp.ne'
    unfold f g
    convert (error_deriv hj x).fun_sub h1 using 1
    ring
  have hm := mono_on he (fun x hx => by
    unfold g
    linarith only [away_sq (ht.trans_le hx.1) hx.2 J]) hu
  unfold f at hm
  rw [at_half] at hm
  linarith only [hm,show 0 ≤ (16:ℝ)/J/(1/2) by positivity]

end PrimeGaps.Fejer
