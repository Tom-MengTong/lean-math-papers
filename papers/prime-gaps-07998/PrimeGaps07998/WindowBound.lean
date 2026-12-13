import PrimeGaps07998.WindowEnergy

/-! A bound on the original rectangle. The width is exactly the length
of the interval covering all translates. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Finset Ratios Saddle

variable {c C U Q H V Y N K R B w D : ℝ} {a b : ℕ} {J : Finset ℕ}
  {f : ℕ → ℂ} {r s : ℤ} {W : ℤ → ℂ}

theorem Tower.squares (h : Tower c C U Q H V Y N K R B w) (g : Frame J a b K N)
    (hf : ∀ t ∈ J, ‖f t‖ ≤ 1) (hr : Row Q r s) :
    (∑ q ∈ Icc r s, ‖cell Y (atFreq f) (carrier J a b) q‖^2) ≤
      2*width w K N*bill C U Q H V N K R B := by
  have hk := h.kp
  have hn := h.np
  have hw := h.wpos
  have ht := h.all_terms g hf
  rw [← assemble hw] at ht
  have hd := Complex.re_le_norm _ |>.trans ht
  rw [Complex.re_sum] at hd
  simp only [Complex.re_ofReal_mul] at hd
  refine (majorize hr _ (fun _ => sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by unfold width;positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q _ => ?_
  have he := cells (g.box h.k h.n) hw Y f q
  linarith only [mul_le_mul_of_nonneg_left he (tent_nn Q q)]

theorem Tower.rectangle (h : Tower c C U Q H V Y N K R B w) (g : Frame J a b K N)
    (hf : ∀ t ∈ J, ‖f t‖ ≤ 1) (hr : Row Q r s) (hd : ∀ n ∈ Icc r s, ‖W n‖ ≤ D) :
    ‖raw Y W (atFreq f) (carrier J a b) r s‖^2 ≤
      (2*Q*D^2) * (2*width w K N*bill C U Q H V N K R B) := by
  have hq := hr.pos
  have ht : (∑ n ∈ Icc r s, ‖W n‖^2) ≤ 2*Q*D^2 := by
    refine (sum_le_sum (g:=fun _ => D^2)
      (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hd i hi) 2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hr.card (sq_nonneg _)
  exact (norm_cauchy (Icc r s) W _).trans
    (mul_le_mul ht (h.squares g hf hr) (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

end PrimeGaps.Strips
