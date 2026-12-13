import PrimeGaps07998.SaddleBase
import PrimeGaps07998.SecondTest

/-! The same finite quadratic sum works at every centre. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Real Osc
variable {A Q l : ℝ} {k : ℤ}

namespace Scale
variable (h : Scale A Q)
include h

theorem ratio : A^2 / Q = 1/A := by
  have := h.ap
  rw [← h.eq]; field_simp

theorem affine (hk : k ∈ band A) : |2*(k:ℝ)+1| ≤ 3*A^2 := by
  have ha := abs_le.mp (h.within hk)
  rw [abs_le]; constructor <;> linarith [h.sqm]

theorem wave_step (hl : 0 ≤ l) (hk : k ∈ band A) :
    ‖e (wave Q l ↑(k+1)) - e (wave Q l k)‖ ≤ 24*l/A := by
  refine (oscillation _ _).trans ?_
  have he : wave Q l ↑(k+1) - wave Q l k = l*(2*(k:ℝ)+1)/Q := by
    unfold wave; push_cast;ring
  rw [he,abs_div,abs_of_pos h.qp,abs_mul,abs_of_nonneg hl]
  calc
    _ ≤ 8 * (l * (3*A^2) / Q) := by gcongr;exact h.qp.le; exact h.affine hk
    _ = 24*l*(A^2/Q) := by ring
    _ = _ := by rw [h.ratio];ring

theorem gauss_bound (h₁ : 1 ≤ l) (h₂ : l ≤ A) :
    ‖gauss A Q l‖ ≤ 60*√Q := by
  have hq := h.qp
  have hl : 0 < l := by linarith
  let v := 2*l/Q
  have hv : 0 < v := by unfold v;positivity
  have hc : Curve (fun i : ℤ => wave Q l i) (-radius A) (radius A-1) v v := by
    refine ⟨hv,le_rfl,?_⟩
    intro i hi j hj hij
    unfold inc v wave
    push_cast
    constructor <;> exact le_of_eq (by ring)
  have hb := hc.second (by have := h.rad_pos;omega)
  refine hb.trans ?_
  have ht : v * ((↑(radius A-1):ℝ) - ↑(-radius A)+1) ≤ 4 := by
    push_cast
    unfold v
    rw [div_mul_eq_mul_div,div_le_iff₀ hq]
    have h0 := mul_le_mul_of_nonneg_left h.rad.2 hl.le
    have hh := mul_le_mul_of_nonneg_right h₂ (sq_nonneg A)
    linarith only [h0,hh,h.eq]
  have hr : 1 ≤ √Q * √v := by
    rw [← Real.sqrt_mul hq.le,Real.one_le_sqrt]
    unfold v
    rw [mul_div_cancel₀ _ hq.ne']
    linarith
  rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr hv)]
  linarith

end Scale
end PrimeGaps.Saddle
