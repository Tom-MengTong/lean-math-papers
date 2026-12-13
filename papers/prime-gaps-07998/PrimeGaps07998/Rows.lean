import PrimeGaps07998.PowerTail

/-! Source and target rows together. Their sum differs from t by a
single explicitly bounded remainder evaluated at exp(tL)/d. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset

variable {L t : ℝ} {K N : ℕ}

theorem row_error (hl : 0 < L) {d : ℕ} (hd : d ∈ ids (cutoff L t)) :
    |rowSum (cutoff L t) d L - t| ≤ 6 / L := by
  have h0 : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have h1 : 1 ≤ Real.exp (t*L) / d :=
    (one_le_div h0).mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp hd).2)
  have he : rowSum (cutoff L t) d L - t = remainder (Real.exp (t*L) / d) / L := by
    rw [rowSum,density,← sum_div,scale,remainder,Nat.floor_div_natCast,
      Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp, mangoldtSum,cutoff]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hl]
  obtain ⟨ha,hb⟩ := remainder_tight h1
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,hb⟩) hl.le

theorem rows (N : ℕ) (L : ℝ) (a b : Column) :
    cost N L a b = edge N L a b +
      ∑ d ∈ ids N, (1 - rowSum N d L) * (a d * b d / d) := by
  rw [edge_identity,source_by_rows]
  rw [harm,targetDiag,add_sub_assoc,add_sub_assoc]
  simp only [← sum_sub_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun d _ => ?_)
  rw [rowSum,scale]
  ring

theorem cost_rows (hl : 100 ≤ L) (ht : t ≤ 1) (hK : K ≤ cutoff L 1)
    {f g : Column} (hf : Small K f) (hg : Small K g) :
    let N := cutoff L t
    let a := R K L f
    let b := R K L g
    |cost N L a b - (edge N L a b + (1-t)*harm N a b)| ≤ 60 / L := by
  intro N a b
  have h : 0 < L := by linarith
  rw [rows,add_sub_add_left_eq_sub,harm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ ids N, 6/L * |a d * b d / d| := by
      refine sum_le_sum fun d hd => ?_
      rw [← sub_mul,abs_mul,show 1-rowSum N d L-(1-t) = -(rowSum N d L-t) by ring,abs_neg]
      exact mul_le_mul_of_nonneg_right (row_error h hd) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (prefix_abs hl (cutoff_mono h.le ht) hK hf hg)
        (show 0 ≤ 6/L by positivity)).trans_eq ?_
      ring

end PrimeGaps.Pair
