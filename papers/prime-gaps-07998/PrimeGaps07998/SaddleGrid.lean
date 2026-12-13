import PrimeGaps07998.SaddleGauss

/-! Integer tiles of the saddle grid, including both roundings. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Real Osc

structure Centre (A Q s r : ℝ) : Prop extends Scale A Q where
  slope : r^2*Q = s
  rl : 1/2 ≤ r
  ru : r ≤ 2

namespace Centre
variable {A Q s r : ℝ} {k q : ℤ} (h : Centre A Q s r)
include h

theorem ranges : Q/4 ≤ s ∧ s ≤ 4*Q := by
  have hl : 1/4 ≤ r^2 := by nlinarith [h.rl]
  have hu : r^2 ≤ 4 := by nlinarith [h.rl,h.ru]
  constructor <;> linarith [h.slope,mul_le_mul_of_nonneg_right hl h.qp.le,
    mul_le_mul_of_nonneg_right hu h.qp.le]

theorem grid_step (hk : k ∈ band A) :
    |grid Q s r ↑(k+1) - grid Q s r k - r| ≤ 2/A := by
  have he : grid Q s r ↑(k+1) - grid Q s r k - r = (2*(k:ℝ)+1)/(2*Q) := by
    unfold grid;push_cast;ring
  rw [he,abs_div,abs_of_pos (by linarith [h.qp] : 0 < 2*Q)]
  have hu : (3*A^2) / (2*Q) ≤ 2/A := by
    rw [div_le_div_iff₀ (by linarith [h.qp]) h.ap]; linarith [h.eq,h.qp]
  exact (div_le_div_of_nonneg_right (h.affine hk) (by linarith [h.qp])).trans hu

theorem step_bounds (hk : k ∈ band A) :
    grid Q s r k ≤ grid Q s r ↑(k+1) ∧ grid Q s r ↑(k+1) ≤ grid Q s r k + 3 := by
  have ha : 2/A ≤ 1/2 := by rw [div_le_iff₀ h.ap];linarith [h.big]
  constructor <;> linarith [abs_le.mp (h.grid_step hk),h.rl,h.ru]

theorem advance (hk : k ∈ band A) :
    pos Q s r k ≤ pos Q s r (k+1) := Int.floor_mono (h.step_bounds hk).1

theorem tile_size (hk : k ∈ band A) :
    ((tile Q s r k).card:ℝ) = ↑(pos Q s r (k+1)) - (pos Q s r k : ℝ) := by
  rw [tile,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h.advance hk))]
  push_cast; rfl

theorem tile_count (hk : k ∈ band A) : ((tile Q s r k).card:ℝ) ≤ 4 := by
  rw [h.tile_size hk,pos,pos]
  linarith [(h.step_bounds hk).2,Int.floor_le (grid Q s r ↑(k+1)),Int.lt_floor_add_one (grid Q s r k)]

theorem tile_offset (hk : k ∈ band A) (hq : q ∈ tile Q s r k) :
    |(q:ℝ)-grid Q s r k| ≤ 3 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
  have hm : grid Q s r k < q := Int.floor_lt.mp hl
  have hn : (q:ℝ) ≤ grid Q s r ↑(k+1) := Int.le_floor.mp hu
  rw [abs_le];constructor <;> linarith [(h.step_bounds hk).2]

theorem quadratic {x : ℝ} (hx : |x| ≤ A^2) : 0 ≤ x^2/(2*Q) ∧ x^2/(2*Q) ≤ A^2/1000 := by
  have hs : x^2 ≤ (A^2)^2 := by rw [← sq_abs];gcongr
  have hq := h.qp
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ)<2*Q)).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right h.big₂ (sq_nonneg A),hs,sq_nonneg (A^2)]

theorem drift {x : ℝ} (hx : |x| ≤ A^2) : |grid Q s r x - s| ≤ 3*A^2 := by
  have hr : |r*x| ≤ 2*A^2 := by
    rw [abs_mul,abs_of_nonneg (by linarith [h.rl] : 0 ≤ r)]
    gcongr;exact h.ru
  rw [grid,abs_le]
  constructor <;> linarith [h.quadratic hx,abs_le.mp hr,sq_nonneg A]

theorem offset (hk : k ∈ band A) (hq : q ∈ tile Q s r k) : |(q:ℝ)-s| ≤ 4*A^2 := by
  have hb : 3 ≤ A^2 := by nlinarith [h.big]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.tile_offset hk hq),abs_le.mp (h.drift (h.within hk))]

theorem tile_bounds (hk : k ∈ band A) (hq : q ∈ tile Q s r k) :
    Q/8 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 5*Q := by
  have hh := abs_le.mp (h.offset hk hq)
  constructor <;> linarith [h.ranges,h.big₂,sq_nonneg A]

end Centre
end PrimeGaps.Saddle
