import PrimeGaps07998.HighAlgebra

/-! A gain in every high-frequency dyadic rectangle, with any bounded long weight. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

open Finset Ratios

def bandCost (C L : ℝ) := 100000000*(1+C)*L*p L (1-α/2)
variable {L d s k Y c C D : ℝ} {r u : ℤ} {a b : ℕ}
  {J : Finset ℕ} {f : ℕ → ℂ} {W : ℤ → ℂ}

theorem band_sq (C L : ℝ) : bandCost C L ^ 2 = (100000000*(1+C)*L)^2*p L (2-α) := by
  rw [bandCost,mul_pow,ppow]
  congr 2
  push_cast
  ring

theorem high (h : Slice L d s k) (h₀ : Basic L c) (hc : Law c C)
    (hf : s+0.02 < k+1-d) (hy : exp L ^ 2/2 ≤ Y) (hz : Y ≤ 2*exp L ^ 2)
    (g : Frame J a b (p L k) (p L (1+d-s))) (hr : Row (p L s) r u)
    (hd : 0 ≤ D) (hw : ∀ q ∈ Icc r u, ‖W q‖ ≤ D) (he : ∀ j ∈ J, ‖f j‖ ≤ 1) :
    ‖raw Y W (atFreq f) (carrier J a b) r u‖ ≤ p L k*D*bandCost C L := by
  have ht := tower_ok h h₀ hc hf hy hz
  have htp := tpos L d s k
  have h₁ : tiny L d s k ≤ 1 := by linarith [small_tiny h h₀ hf,hc.cu]
  have hp := ht.rectangle g he hr hw
  have hb := (norm_nonneg _).trans (ht.all_terms g he)
  have hc' := hc.pos
  have hh := h.lp
  have he' := pos L (1-α/2)
  apply le_of_sq_le_sq _ (by unfold bandCost;have := pos L k;positivity)
  rw [mul_pow,mul_pow,band_sq]
  refine hp.trans ((clean ht.kp ht.np htp h₁ (pos L s) hb D).trans ?_)
  exact mul_le_mul_of_nonneg_left (clean_total h.hl hc.pos (pos L _)
    (zero_charge L d s k) (near_charge h (baseR_bounds L d hy hz).2)
    (far_charge h hc.pos) h.logk (logR h hz hy) (ht.k.trans ht.start)) (by positivity)

end PrimeGaps.Free
