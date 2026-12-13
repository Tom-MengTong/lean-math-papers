import PrimeGaps07998.ShellBlock

/-! Restore every prefix block, then sum over the full set of supplementary cofactors with a single total mass bound. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

def shellPrice (L : ℝ) := 2*(5*L*blockPrice L)

theorem shell_inner (h : Ready L c C) (be : Regime L y z (exp (β*L))) (hl : 0 < l) :
    |∑ q ∈ valid L l, tagWeight L q * entry (cutoff L β) (top L β y) y z q| ≤
      5*L*blockPrice L := by
  rw [to_mask h.lp hl,Masks.pair]
  refine (Fejer.dyadic_abs (block_pos L) ?_).trans ?_
  · intro a b ha _ hb hc
    exact dyad_bound h be hl ha hb hc
  have hu : (axis L:ℝ) ≤ p L 2 :=
    (axis_size le_rfl).trans (pmono h.lp.le (by norm_num))
  exact mul_le_mul_of_nonneg_right (Fejer.log_cap h.basic.big hu) (block_pos L)

theorem shell_tag (h : Ready L c C) (be : Regime L y z (exp (β*L))) :
    |unitSum L β y z (shellSet (ceiling L) L)| ≤ shellPrice L := by
  rw [unit_shell h.lp]
  have hn : 0 ≤ 5*L*blockPrice L :=
    mul_nonneg (mul_nonneg (by norm_num) h.lp.le) (block_pos L)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun l => screen L l * (5*L*blockPrice L)) ?_).trans ?_)
  · intro l hl
    rw [abs_mul,abs_of_nonneg (screen_nn h.lp.le l)]
    exact mul_le_mul_of_nonneg_left (shell_inner h be (mem_Icc.mp hl).1)
      (screen_nn h.lp.le l)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (screen_charge be.large) hn

def bill (L : ℝ) := price L + shellPrice L

theorem all_tags (h : Ready L c C) {t : ℝ} (be : Regime L y z (exp (t*L)))
    {K : Finset ℕ} (g : Tag L t K) : |unitSum L t y z K| ≤ bill L := by
  have hs : 0 ≤ shellPrice L := by
    have := block_pos L
    have := h.lp
    unfold shellPrice; positivity
  cases g with
  | old hr ht hu => exact (old_tag h be hr ht hu).trans (le_add_of_nonneg_right hs)
  | wideRow hr hr' ht hu =>
    exact (wide_tag h be hr hr' ht hu).trans (le_add_of_nonneg_right hs)
  | shell => exact (shell_tag h be).trans (le_add_of_nonneg_left (price_pos L).le)

end PrimeGaps.HB
