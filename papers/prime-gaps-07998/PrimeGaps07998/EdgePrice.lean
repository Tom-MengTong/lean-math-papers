import PrimeGaps07998.EdgeGeometry
import PrimeGaps07998.CountHits

/-! A narrow product cutoff, including its genuine integer hits, on both sides of the square root. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {L c C x y z : ℝ} {Q : ℕ}
namespace Level
variable (g : Level L x) (h : Ample L c C) (e : Fejer.Ends L y z)
include g h e

theorem actual : (∑ k ∈ edge L x, hits (y/k) (z/k)) ≤ 20*goal L := by
  have hp := g.xp
  have he : 0 < y := lt_of_lt_of_le (by positivity) e.low
  have hz := he.trans_le e.order
  have step (k : ℕ) : hits (y/k) (z/k) ≤ exp L/k+1 := by
    refine (hits_le (by positivity : 0 ≤ z/k)).trans ?_
    rw [← sub_div]
    exact add_le_add (div_le_div_of_nonneg_right e.length (by positivity)) le_rfl
  rcases le_total x (exp L) with h₁|h₁
  · refine (sum_le_sum fun k _ => step k).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    have hh := mul_le_mul_of_nonneg_right h₁ (tp L).le
    rw [tg] at hh
    linarith only [g.harmonic h,g.count h,hh,gp L]
  · refine (swap_hits hp g.upper he.le e.order).trans ?_
    have hu := hp.trans_le g.upper
    have hi (k : ℕ) (hk : k ∈ win (y/right L x) (z/x)) :
        hits (y/k) (z/k) ≤ 5*x/exp L := by
      have hk' := (mem_win (by positivity) (by positivity) |>.mp hk).1
      have ht := (div_lt_iff₀ hu).mp hk'
      have hm := mul_le_mul_of_nonneg_left (g.r2 h) (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
      have hk0 : 0 < (k:ℝ) := (div_pos he hu).trans hk'
      refine (step k).trans ?_
      have hu' : exp L/k ≤ 4*x/exp L := by
        rw [div_le_div_iff₀ hk0 (exp_pos _)]
        linarith only [e.low,ht,hm]
      refine (add_le_add hu' ((one_le_div (exp_pos L)).mpr h₁)).trans_eq ?_
      ring
    refine (sum_le_sum hi).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (g.project_count h e) (by positivity)).trans_eq ?_
    rw [← tg]
    field_simp
    ring

theorem total (hQ : (Q:ℝ) ≤ exp (2*L)) :
    (∑ k ∈ edge L x, ∑ q ∈ Icc 1 Q, |kernel y z k q|) ≤ 26*B L*goal L := by
  have hl := h.lp
  refine (sum_le_sum (fun k hk => h.k_row e hQ (win_pos hk))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (g.actual h e) (bp L).le
  have hm := mul_le_mul h.bl (g.harmonic h) (by positivity) (bp L).le
  unfold edge at hh hm
  linarith only [hh,hm]
end Level

end PrimeGaps.HB
