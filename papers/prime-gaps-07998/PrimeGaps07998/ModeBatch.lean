import PrimeGaps07998.ModeScale

/-! The oscillatory contribution summed over all lines and all
stationary labels. The triangular weight is never replaced by 1. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Lines Real Saddle Finset Osc

structure Batch (c C U Q H V Y N K D j i : ℝ) (a b : ℕ) : Prop where
  law : Law c C
  zone : Zone U Q H
  data : Data N K D j i
  level : Level Q H Y D N
  start : N ≤ a
  stop : (b:ℝ) ≤ 2*N
  small : 4*D/(K*N) ≤ c
  vp : 0 < V
  long : 2*V^2 ≤ √(N*D/K)
  yp : 0 < Y

variable {c C U Q H V Y N K D j i w : ℝ} {a b l : ℕ} {p : Point}

theorem Data.quotient_range (g : Data N K D j i) (ha : N ≤ a) (hb : (b:ℝ) ≤ 2*N)
    (hp : p ∈ strip j i D a b) :
    D/(N*N)/4 ≤ quotient j i p ∧ quotient j i p ≤ 2*(D/(N*N)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := strip_mem.mp hp
  have hx : N ≤ (p.1:ℝ) := ha.trans (Nat.cast_le.mpr h₁.1)
  have hy : N ≤ (p.2:ℝ) := ha.trans (Nat.cast_le.mpr h₂.1)
  have hu : (p.1:ℝ) ≤ 2*N := (Nat.cast_le.mpr h₁.2).trans hb
  have hv : (p.2:ℝ) ≤ 2*N := (Nat.cast_le.mpr h₂.2).trans hb
  have hn := g.n
  have hd := g.dp
  have ht := hn.trans_le hx
  have hs := hn.trans_le hy
  unfold quotient
  rw [show D/(N*N)/4 = D/(2*N*(2*N)) by ring,← mul_div_assoc]
  exact ⟨div_le_div₀ (hd.le.trans h₃) h₃ (by positivity) (by gcongr),
    div_le_div₀ (by positivity) h₄.le (by positivity) (by gcongr)⟩

namespace Batch
variable (h : Batch c C U Q H V Y N K D j i a b)
include h

theorem range (hp : p ∈ strip j i D a b) :
    Q^2/1024 ≤ Y*quotient j i p ∧ Y*quotient j i p ≤ H*Q^2 := by
  obtain ⟨hl,hu⟩ := h.data.quotient_range h.start h.stop hp
  constructor
  · linarith only [h.level.lo,mul_le_mul_of_nonneg_left hl h.yp.le,sq_nonneg Q]
  · linarith only [h.level.hi,mul_le_mul_of_nonneg_left hu h.yp.le]

theorem one_mode (hw : 0 < w) (hl : l ∈ spectrum H) :
    ‖∑ p ∈ strip j i D a b, (cut w (quotient j i p):ℂ) * mode Q (Y*quotient j i p) l‖ ≤
      C*(2*H*U/V+2/U)*(9*N*D/K) := by
  have hy := h.yp
  have hn := h.data.n
  have hk := h.data.k
  have hd := h.data.dp
  have hc := h.law.pos
  have hv := h.vp
  have hu := h.zone.up
  have hh := h.zone.hp
  have hq := h.zone.qp
  have h₁ : 0 < (l:ℝ) := zero_lt_one.trans_le (spectrum_limits hl).1
  obtain ⟨S,hs,hs₁,hs₂,he⟩ := h.zone.mode_scale hy hd hn h.level hl
  have hs' : 0 < S := by linarith
  have eq (x : ℝ) : (cut w x:ℂ)*mode Q (Y*x) l =
      joint w Q (Y/l) x * e ((2*√(l*Y))*√x) := by
    rw [joint,mode,Complex.ofReal_mul,div_mul_eq_mul_div,← mul_assoc (l:ℝ),
      sqrt_mul (by positivity : 0 ≤ (l:ℝ)*Y),mul_assoc,mul_assoc]
  simp only [eq]
  refine (h.law.strip_sum h.data h.start h.stop h.small hv h.long hs (by positivity) he
    (joint_weight hw hq (by positivity))).trans ?_
  have hb : 1/S ≤ 2/U := by rw [div_le_div_iff₀ hs' hu];linarith
  gcongr

theorem main_bound (hw : 0 < w) :
    ‖∑ p ∈ strip j i D a b, (cut w (quotient j i p):ℂ) *
      transform (U^2) Q (Y*quotient j i p) H‖ ≤
      5*H*(60*U^3*(C*(2*H*U/V+2/U)*(9*N*D/K))) := by
  have hy := h.yp
  have hn := h.data.n
  have hk := h.data.k
  have hd := h.data.dp
  have hc := h.law.pos
  have hv := h.vp
  have hu := h.zone.up
  have hh := h.zone.hp
  simp only [transform,mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have ht (l : ℕ) (hl : l ∈ spectrum H) :
      ‖∑ p ∈ strip j i D a b, (cut w (quotient j i p):ℂ) *
        (gauss (U^2) Q l * mode Q (Y*quotient j i p) l)‖ ≤
        60*U^3*(C*(2*H*U/V+2/U)*(9*N*D/K)) := by
    simp_rw [mul_left_comm _ (gauss (U^2) Q l),← mul_sum]
    rw [norm_mul]
    exact mul_le_mul (h.zone.gauss hl) (h.one_mode hw hl) (norm_nonneg _) (by positivity)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (spectrum_size h.zone.h) (by positivity)

end Batch
end PrimeGaps.Strips
