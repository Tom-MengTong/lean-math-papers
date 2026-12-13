import PrimeGaps07998.ModeBatch

/-! A signed saving for the true reciprocal kernel on a nonzero
determinant strip. Both the oscillatory term and the exact remainder
are accounted for. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Saddle Finset

def peak (Q Y w x : ℝ) := (cut w x : ℂ)*full Q (Y*x)
def price (C H U V : ℝ) := 2000000000*(1+C)*H^2*(U^2+U^4/V)

variable {c C U Q H V Y N K D j i w : ℝ} {a b : ℕ}

theorem price_nn (hc : 0 < C) (hv : 0 < V) : 0 ≤ price C H U V := by
  unfold price;positivity

namespace Batch
variable (h : Batch c C U Q H V Y N K D j i a b)
include h

theorem error (hw : 0 < w) :
    ‖(∑ p ∈ strip j i D a b, peak Q Y w (quotient j i p)) -
      ∑ p ∈ strip j i D a b, (cut w (quotient j i p):ℂ) *
        transform (U^2) Q (Y*quotient j i p) H‖ ≤
       (18*N*D/K)*(102000000*H^2*U^2) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he (p : Point) (hp : p ∈ strip j i D a b) :
      ‖peak Q Y w (quotient j i p) - (cut w (quotient j i p):ℂ) *
          transform (U^2) Q (Y*quotient j i p) H‖ ≤ 102000000*H^2*U^2 := by
    rw [peak,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cut_nn _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_le hw.le _)).trans
      (formula h.zone.scale h.zone.h h.zone.small (h.range hp).1 (h.range hp).2)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.data.size h.start h.stop) (by positivity)

theorem saving (hw : 0 < w) :
    ‖∑ p ∈ strip j i D a b, peak Q Y w (quotient j i p)‖ ≤ price C H U V*(N*D/K) := by
  have hn := h.data.n
  have hk := h.data.k
  have hd := h.data.dp
  have hc := h.law.pos
  have hv := h.vp
  have hu := h.zone.up
  have hh := h.zone.hp
  have hb := (norm_add_le _ _).trans (add_le_add (h.error hw) (h.main_bound hw))
  rw [sub_add_cancel] at hb
  refine hb.trans ?_
  have hm : H*U^2 ≤ H^2*U^2 := by
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.zone.h]) (sq_nonneg _)
  calc
    _ = (1836000000*H^2*U^2 + 5400*C*(H^2*(U^4/V)+H*U^2))*(N*D/K) := by
      field_simp;ring
    _ ≤ price C H U V*(N*D/K) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold price
      linarith only [mul_le_mul_of_nonneg_left hm hc.le,
        show 0 ≤ H^2*U^2 by positivity, show 0 ≤ H^2*(U^4/V) by positivity,
        show 0 ≤ C*H^2*U^2 by positivity, show 0 ≤ C*H^2*(U^4/V) by positivity]

end Batch
end PrimeGaps.Strips
