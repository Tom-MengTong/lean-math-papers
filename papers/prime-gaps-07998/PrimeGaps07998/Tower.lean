import PrimeGaps07998.GeometricTail

/-! Common scales for the whole off-diagonal. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Finset

structure Tower (c C U Q H V Y N K R B w : ℝ) : Prop where
  law : Law c C
  zone : Zone U Q H
  n : 1 ≤ N
  k : 1 ≤ K
  wpos : 0 < w
  yp : 0 < Y
  vp : 0 < V
  low : Y*R = Q^2*N^2/128
  high : Y*B ≤ H*Q^2*N^2/2
  top : w*B = 4*N^2
  start : K ≤ R
  big : 4 ≤ N*R/K
  small : 4*B/(K*N) ≤ c
  long : 2*V^2 ≤ √(N*R/K)

namespace Tower
variable {c C U Q H V Y N K R B w D j i : ℝ} {a b : ℕ}
variable (h : Tower c C U Q H V Y N K R B w)
include h

theorem np : 0 < N := zero_lt_one.trans_le h.n
theorem kp : 0 < K := zero_lt_one.trans_le h.k
theorem rp : 0 < R := h.kp.trans_le h.start
theorem bp : 0 < B := pos_of_mul_pos_right (h.top.symm ▸
  (show 0 < 4*N^2 by have := h.np;positivity)) h.wpos.le

theorem batch (ha : N ≤ a) (hb : (b:ℝ) ≤ 2*N)
    (hj : j ∈ Set.Icc K (2*K)) (hi : i ∈ Set.Icc K (2*K)) (hr : R ≤ D) (hd : D ≤ B) :
    Batch c C U Q H V Y N K D j i a b := by
  have hk := h.kp
  have hn := h.np
  have hy := h.yp
  have hh : 4*D/(K*N) ≤ c := le_trans (by gcongr) h.small
  have hu : D ≤ N*K := by
    have hl := (div_le_iff₀ (by positivity)).mp (hh.trans h.law.cu)
    linarith [mul_pos hn hk]
  have hm : N*R/K ≤ N*D/K := by gcongr
  refine ⟨h.law,h.zone,⟨hk,hn,h.start.trans hr,hu,h.big.trans hm,hj.1,hj.2,hi.1,hi.2⟩,
    ⟨?_,?_⟩,ha,hb,hh,h.vp,h.long.trans (sqrt_le_sqrt hm),hy⟩
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr hy.le,h.low]
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd hy.le,h.high]

theorem outside {p : Point} (ha : N ≤ a) (hb : (b:ℝ) ≤ 2*N)
    (hp : p ∈ Icc a b ×ˢ Icc a b) (he : B < delta j i p) :
    peak Q Y w (quotient j i p) = 0 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have hx := h.np.trans_le (ha.trans (Nat.cast_le.mpr (mem_Icc.mp h₁).1))
  have hy := h.np.trans_le (ha.trans (Nat.cast_le.mpr (mem_Icc.mp h₂).1))
  have h₁' := (Nat.cast_le.mpr (mem_Icc.mp h₁).2).trans hb
  have h₂' := (Nat.cast_le.mpr (mem_Icc.mp h₂).2).trans hb
  have hw := h.wpos
  have hh : 1 ≤ w*quotient j i p := by
    rw [quotient,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hc := mul_le_mul h₁' h₂' hy.le (hy.le.trans h₂')
    linarith only [hc,mul_le_mul_of_nonneg_left he.le hw.le,h.top]
  have hm := hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hw.le)
  rw [peak,cut,max_eq_right (sub_nonpos.mpr hm),Complex.ofReal_zero,zero_mul]

theorem positive (ha : N ≤ a) (hb : (b:ℝ) ≤ 2*N)
    (hj : j ∈ Set.Icc K (2*K)) (hi : i ∈ Set.Icc K (2*K)) :
    ‖∑ p ∈ Icc a b ×ˢ Icc a b with R ≤ delta j i p, peak Q Y w (quotient j i p)‖ ≤
      2*(price C H U V*N/K)*B := by
  have hk := h.kp
  have hn := h.np
  have hp := price_nn (H:=H) (U:=U) h.law.pos h.vp
  refine geometric_tail _ _ _ h.rp h.bp.le (by positivity) (fun _ hp he => h.outside ha hb hp he) ?_
  intro D hr hd
  exact ((h.batch ha hb hj hi hr hd).saving h.wpos).trans_eq (by ring)

end Tower
end PrimeGaps.Strips
