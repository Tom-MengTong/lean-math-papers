import PrimeGaps07998.WindowFirst

/-! Both row sums are taken on the uncut graph. The varying column is
restricted only at the sample in the harmonic product. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset

variable {L l r : ℝ} {f g : Column}

theorem window_rows (hL : 100 ≤ L) (hw : GoodWindow l r)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let N := cutoff L β
    let K := cutoff L H
    let a := R K L f
    let u := win L l r (R K L g)
    |cost N L a u - (edge N L a u + (1-β)*((r-l)*diag K L f g))| ≤
      60/L + 2*errA L := by
  intro N K a u
  have hl : 0 < L := by linarith
  have hn : N ≤ cutoff L 1 := cutoff_mono hl.le (by norm_num [β])
  have hk : K ≤ cutoff L 1 := cutoff_mono hl.le (by norm_num [H])
  refine (abs_sub_le _ (edge N L a u + (1-β)*harm N a u) _).trans (add_le_add ?_ ?_)
  · rw [rows,add_sub_add_left_eq_sub,harm,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ ids N, 6/L * |a d * u d / d| := by
        refine sum_le_sum fun d hd => ?_
        rw [← sub_mul,abs_mul,show 1-rowSum N d L-(1-β) = -(rowSum N d L-β) by ring,abs_neg]
        exact mul_le_mul_of_nonneg_right (row_error hl hd) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (win_bound hL hn hk hf hg l r)
          (show 0 ≤ 6/L by positivity)).trans_eq ?_
        ring
  · rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num [β] : |1-β| ≤ 1)).trans
      (A_win hL hw.half hw.order hw.right hf hg)

end PrimeGaps.Pair
