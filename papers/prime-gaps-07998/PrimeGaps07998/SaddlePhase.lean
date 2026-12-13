import PrimeGaps07998.SaddleGrid

/-! Algebraic, fourth-order remainder at the parabolic grid. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Osc Finset Real

def value (Q X : ℝ) (q : ℤ) : ℂ := (tent Q q : ℂ) * e (X/q)
def model (Q s l : ℝ) (k : ℤ) : ℂ := (tent Q s : ℂ) * e (2*l*s) * e (wave Q l k)

namespace Centre
variable {A Q s r X : ℝ} {k q : ℤ} (h : Centre A Q s r)
include h

theorem defect (x y : ℝ) :
    (y-s)^2-x^2*y/Q =
      (y-grid Q s r x)*((y-s)+(grid Q s r x-s)-x^2/Q)-(x^2/(2*Q))^2 := by
  have := h.qp
  unfold grid
  rw [← h.slope]
  field_simp
  ring

theorem tile_defect (hk : k ∈ band A) (hq : q ∈ tile Q s r k) :
    |((q:ℝ)-s)^2-(k:ℝ)^2*q/Q| ≤ 25*A^2 := by
  have hb := h.within hk
  have hx : (k:ℝ)^2 ≤ (A^2)^2 := by rw [← sq_abs];gcongr
  have ht := h.quadratic hb
  have hu : (k:ℝ)^2/(2*Q) ≤ A := by
    rw [div_le_iff₀ (by linarith [h.qp] : 0 < 2*Q),← h.eq]
    linarith only [hx,sq_nonneg (A^2)]
  have hj : |((q:ℝ)-s)+(grid Q s r k-s)-(k:ℝ)^2/Q| ≤ 8*A^2 := by
    have he : (k:ℝ)^2/Q = 2*((k:ℝ)^2/(2*Q)) := by ring
    rw [he,abs_le]
    constructor <;> linarith [abs_le.mp (h.offset hk hq),abs_le.mp (h.drift hb),sq_nonneg A]
  rw [h.defect]
  refine (abs_sub _ _).trans ?_
  have hsq := abs_of_nonneg (sq_nonneg ((k:ℝ)^2/(2*Q)))
  rw [abs_mul,hsq]
  have he := mul_le_mul (h.tile_offset hk hq) hj (abs_nonneg _) (by norm_num)
  have hu₂ := pow_le_pow_left₀ ht.1 hu 2
  linarith only [he,hu₂]

theorem phase (l : ℕ) (hX : X = (l:ℝ)*s^2)
    (hk : k ∈ band A) (hq : q ∈ tile Q s r k) :
    ‖e (X/q) - e (2*l*s) * e (wave Q l k)‖ ≤ 1600*l/A := by
  have hq₀ := (h.tile_bounds hk hq).1
  have hp : 0 < (q:ℝ) := by linarith [h.qp]
  have hi : X/q + (↑((l:ℤ)*q):ℝ) - (2*(l:ℝ)*s+wave Q l k) =
      l*(((q:ℝ)-s)^2-(k:ℝ)^2*q/Q)/q := by
    rw [hX,wave];push_cast;have := h.qp;field_simp;ring
  rw [← e_add,← e_period (X/q) (-((l:ℤ)*q)),Int.cast_neg,sub_neg_eq_add]
  refine (oscillation _ _).trans ?_
  rw [hi,abs_div,abs_of_pos hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hn := h.qp
  calc
    _ ≤ 8*(l*(25*A^2)/(Q/8)) := by gcongr; exact h.tile_defect hk hq
    _ = _ := by have := h.ap;rw [← h.eq];field_simp;ring

theorem approx_value (l : ℕ) (hl : 1 ≤ (l:ℝ)) (hX : X = (l:ℝ)*s^2)
    (hk : k ∈ band A) (hq : q ∈ tile Q s r k) :
    ‖value Q X q - model Q s l k‖ ≤ 1604*l/A := by
  have hd : |tent Q q - tent Q s| ≤ 4/A := by
    refine (tent_lip h.qp _ _).trans ((div_le_div_of_nonneg_right (h.offset hk hq) h.qp.le).trans_eq ?_)
    rw [mul_div_assoc,h.ratio];ring
  have he : value Q X q - model Q s l k =
      ((tent Q q:ℂ)-tent Q s)*e (X/q) + (tent Q s:ℂ)*(e (X/q)-e (2*l*s)*e (wave Q l k)) := by
    unfold value model;ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_e,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
  have he₂ := mul_le_mul (tent_le Q s) (h.phase l hX hk hq) (norm_nonneg _) zero_le_one
  refine (add_le_add hd he₂).trans ?_
  rw [one_mul,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) h.ap.le

end Centre
end PrimeGaps.Saddle
