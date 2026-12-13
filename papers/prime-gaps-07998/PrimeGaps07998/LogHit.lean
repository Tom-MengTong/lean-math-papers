import PrimeGaps07998.Hyperbola

/-! Freezing log on the true hit set costs its actual length times
the relative width, even when an endpoint is integral. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset

def logSlip (Y Z : ℝ) := (logSum ⌊Z⌋₊ - logSum ⌊Y⌋₊) - Real.log Y * hits Y Z

theorem hits_card {Y Z : ℝ} (h : Y ≤ Z) :
    hits Y Z = (↑(#(Ioc ⌊Y⌋₊ ⌊Z⌋₊)) : ℝ) := by
  rw [hits,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono h)]

theorem logSlip_le {Y Z : ℝ} (hy : 0 < Y) (hz : Y ≤ Z) :
    |logSlip Y Z| ≤ (Z-Y)/Y * hits Y Z := by
  rw [logSlip,logSum,logSum,sub_step _ _ (Nat.floor_mono hz),hits_card hz,mul_comm (Real.log _),
    ← nsmul_eq_mul,← sum_const,← sum_sub_distrib,mul_comm ((Z-Y)/Y),← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  have hl := (Nat.floor_lt hy.le).mp (mem_Ioc.mp hn).1
  have hu := (Nat.le_floor_iff (hy.le.trans hz)).mp (mem_Ioc.mp hn).2
  have hp := hy.trans hl
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hl.le)),
    ← Real.log_div hp.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hy)).trans ?_
  rw [sub_div,div_self hy.ne']
  gcongr

theorem logCount_le {Y Z P : ℝ} (hy : 0 ≤ Y) (hz : Y ≤ Z) (hp : Z ≤ P) (hh : 1 ≤ P) :
    logSum ⌊Z⌋₊ - logSum ⌊Y⌋₊ ≤ (Z-Y+1)*Real.log P := by
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hits_le (hy.trans hz)) (Real.log_nonneg hh))
    rw [logSum,logSum,sub_step _ _ (Nat.floor_mono hz),hits_card hz,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun n hn => ?_
    have hl := (Nat.floor_lt hy).mp (mem_Ioc.mp hn).1
    exact Real.log_le_log (hy.trans_lt hl) (((Nat.le_floor_iff (hy.trans hz)).mp
      (mem_Ioc.mp hn).2).trans hp)

end PrimeGaps.Sharp
