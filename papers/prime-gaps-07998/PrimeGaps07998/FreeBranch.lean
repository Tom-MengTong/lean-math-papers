import PrimeGaps07998.RealRow
import PrimeGaps07998.CutLevels

/-! A single uniform allowance for the two free-coordinate branches before restoring a possible logarithm. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

structure Branch (d s : ℝ) : Prop where
  dmax : d ≤ 0.20562
  s0 : 0 ≤ s
  large : 0.3 ≤ 1+d-s
  route : s ≤ 0.21 ∨ Grouping.Range d s

def pay (L : ℝ) := p L (1-3*ρ)

variable {L c C d s : ℝ} {a b q : ℕ}

theorem pay_pos (L : ℝ) : 0 < pay L := pos _ _
theorem Branch.upper (g : Branch d s) : s ≤ 0.83 := by
  rcases g.route with h|h
  · linarith
  · exact h.shi

theorem Branch.base (g : Branch d s) (h : Ample L c C) :
    1 ≤ p L s := pone h.lp.le g.s0

theorem Branch.q_cap (g : Branch d s) (h : Ample L c C) : 2*p L s ≤ p L 2 :=
  h.shift (by unfold δ ρ Grouping.α;linarith [g.upper])

theorem Branch.m_cap (g : Branch d s) (h : Ample L c C) (hb : (b:ℝ) ≤ 2*p L (1+d-s)) :
    (b:ℝ) ≤ exp (2*L) := hb.trans (h.shift (by unfold δ ρ Grouping.α;linarith [g.dmax,g.s0]))

theorem Branch.m_low (g : Branch d s) (h : Ample L c C) :
    2 ≤ p L (1+d-s) := (by linarith [h.big] : (2:ℝ) ≤ B L).trans
  (h.small (by unfold δ ρ Grouping.α;linarith [g.large]))

theorem Branch.product (g : Branch d s) (h : Ample L c C) (hb : (b:ℝ) ≤ 2*p L (1+d-s))
    (hq : q ∈ row (p L s)) : (b:ℝ)*q ≤ 2*exp (1.21*L) := by
  have hs := (in_row (g.base h)).mp hq
  have hh := pos L (1+d-s)
  refine (mul_le_mul hb hs.2 (by positivity) (by positivity)).trans ?_
  rw [mul_assoc 2,mul_left_comm _ (2:ℝ),pmul,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (h.shift (by unfold δ ρ Grouping.α;linarith [g.dmax])) (by norm_num)

theorem Ample.flat (h : Ample L c C) : flatCost C L ≤ B L^5*pay L := by
  have hl := h.lp
  have hn := bp L
  refine mul_le_mul ?_ (pmono h.lp.le (by norm_num [ρ,Grouping.α] : 1-Grouping.α/2 ≤ 1-3*ρ))
    (pos _ _).le (by positivity)
  refine (mul_le_mul h.cc (pow_le_pow_left₀ hl.le h.bl 2) (sq_nonneg L) hn.le).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.one (by decide)

theorem Ample.one_total (h : Ample L c C) (g : Branch d s) (hs : s ≤ 0.21) :
    (∑ q ∈ row (p L s), freeCost L q) ≤ B L^2*pay L := by
  have hl := h.lp
  let Q := ⌊2*p L s⌋₊
  have hn := g.base h
  have hQ : (Q:ℝ) ≤ 2*p L s := Nat.floor_le (by positivity)
  have hi : row (p L s) ⊆ Icc 1 Q := fun q hq =>
    mem_Icc.mpr ⟨by exact_mod_cast hn.trans ((in_row hn).mp hq).1,(mem_Icc.mp hq).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hi (fun q _ _ => by unfold freeCost;positivity)).trans ?_
  simp only [freeCost,div_eq_mul_inv,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel,← mul_sum]
  have hh := harmSum_cap h.basic.big (hQ.trans (g.q_cap h))
  have hu : (Q:ℝ)*exp (0.56*L) ≤ pay L := by
    refine (mul_le_mul_of_nonneg_right hQ (exp_pos _).le).trans ?_
    change 2*p L s*p L 0.56 ≤ _
    rw [mul_assoc,pmul]
    exact h.shift (by unfold δ ρ Grouping.α;linarith)
  have he : exp (0.96*L) ≤ pay L := pmono hl.le (by norm_num [ρ,Grouping.α])
  have hb : 1+12*L ≤ B L^2 := by nlinarith [h.bl,h.big]
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) hh
    (harmSum_nn _) (by have := pay_pos L;positivity)
  unfold harmSum at ht
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hb (pay_pos L).le]

end PrimeGaps.HB
