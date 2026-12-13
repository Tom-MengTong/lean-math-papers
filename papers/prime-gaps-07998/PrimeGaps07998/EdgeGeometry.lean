import PrimeGaps07998.HitSwap

/-! Length and reciprocal mass at either true cutoff. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

def right (L x : ℝ) := x*(1+thin L)
def edge (L x : ℝ) := win x (right L x)
structure Level (L x : ℝ) : Prop where
  low : p L 0.9 ≤ x
  high : x ≤ p L 1.3

variable {L c C x y z : ℝ} {k : ℕ}
namespace Level
variable (g : Level L x)
include g
theorem xp : 0 < x := (pos _ _).trans_le g.low
theorem upper : x ≤ right L x :=
  le_mul_of_one_le_right g.xp.le (le_add_of_nonneg_right (tp L).le)
theorem mem : k ∈ edge L x ↔ x < k ∧ (k:ℝ) ≤ right L x :=
  mem_win g.xp.le (g.xp.le.trans g.upper)
theorem r2 (h : Ample L c C) : right L x ≤ 2*x :=
  (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [h.thin1]) g.xp.le)
theorem unit (h : Ample L c C) : 1 ≤ x*thin L := by
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right g.low (tp L).le))
  rw [thin,pmul]
  exact pone h.lp.le (by norm_num [ρ,Grouping.α])
theorem bound (h : Ample L c C) : x ≤ exp L ^ 2 * thin L := by
  rw [thin,← pe L,ppow,pmul]
  push_cast
  exact g.high.trans (pmono h.lp.le (by norm_num [ρ,Grouping.α]))
theorem count (h : Ample L c C) : ((edge L x).card:ℝ) ≤ 2*(x*thin L) := by
  rw [edge,win_card g.upper]
  have hh := hits_le (Y:=x) (g.xp.le.trans g.upper)
  unfold right at *
  linarith [g.unit h]

theorem harmonic (h : Ample L c C) :
    (∑ k ∈ edge L x, exp L/k) ≤ 2*goal L := by
  have hp := g.xp
  have hu (k) (hk : k ∈ edge L x) : exp L/k ≤ exp L/x :=
    div_le_div_of_nonneg_left (exp_pos _).le hp (g.mem.mp hk).1.le
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul,← tg]
  exact (mul_le_mul_of_nonneg_right (g.count h) (by positivity : 0 ≤ exp L/x)).trans_eq
    (by field_simp)

theorem project_count (h : Ample L c C) (e : Fejer.Ends L y z) :
    ((win (y/right L x) (z/x)).card:ℝ) ≤ 4*exp L ^ 2*thin L/x := by
  have hp := g.xp
  have hu := hp.trans_le g.upper
  have he : 0 ≤ y := le_trans (by positivity) e.low
  have hz := he.trans e.order
  have ht := tp L
  have ho := (div_le_div_of_nonneg_left he hp g.upper).trans
    (div_le_div_of_nonneg_right e.order hp.le)
  rw [win_card ho]
  refine (hits_le (by positivity : 0 ≤ z/x)).trans ?_
  have hs : z/x-y/right L x ≤ ((z-y)+y*thin L)/x := by
    rw [add_div,sub_div]
    have hh : y/x-y/right L x = y*thin L/right L x := by
      unfold right
      field_simp
      ring
    linarith only [hh,div_le_div_of_nonneg_left (mul_nonneg he ht.le) hp g.upper]
  have he' := mul_le_mul_of_nonneg_right (e.order.trans e.high) ht.le
  have hm : exp L ≤ exp L^2*thin L := by
    rw [sq,mul_assoc,tg]
    exact le_mul_of_one_le_right (exp_pos _).le h.growth
  refine (add_le_add hs (le_refl 1)).trans ?_
  rw [div_add_one hp.ne',div_le_div_iff_of_pos_right hp]
  linarith only [e.length,he',hm,g.bound h]
end Level

end PrimeGaps.HB
