import PrimeGaps07998.PolyLink
import PrimeGaps07998.SignCell

/-! A change of variable on each of the 128 charts. Every absolute-value
integral includes the full Taylor error, independently of the sign test. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open MeasureTheory Finset

def area (i : ℕ) : ℝ := ∫ y in (-(D:ℝ))..D, |poly nodes (arg i y)|

theorem area_upper (h : PhaseBatch 0 512) (i : ℕ) :
    area i ≤ (checkCell i:ℝ) / ((L:ℝ)*base) + 2*(D:ℝ)*20000 := by
  have hh := full_charge i
  simp only [charge,Int.cast_zero,zero_sub,zero_add] at hh
  have hu : Continuous (fun y => |poly nodes (arg i y)|) := by unfold arg; fun_prop
  have hv : Continuous (fun y => |pval (coeff i) y| / (base:ℝ)) := by fun_prop
  have hm : -(D:ℝ) ≤ D := neg_le_self (Nat.cast_nonneg _)
  calc
    _ ≤ ∫ y in (-(D:ℝ))..D, |pval (coeff i) y| / (base:ℝ) + 20000 := by
      apply intervalIntegral.integral_mono_on hm (hu.intervalIntegrable _ _)
        ((hv.add continuous_const).intervalIntegrable _ _)
      intro y hy
      have ha := abs_sub_le (poly nodes (arg i y)) (pval (coeff i) y / base) 0
      rw [sub_zero,sub_zero,abs_div,abs_of_pos posBase] at ha
      exact ha.trans ((add_le_add_left (cell_error h i (abs_le.mpr hy)) _).trans_eq (add_comm _ _))
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_div,
        intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,← div_div]
      exact add_le_add_left (div_le_div_of_nonneg_right
        ((le_div_iff₀' posL).mpr hh) posBase.le) _

theorem area_eq (i : ℕ) : area i = 2*(N:ℝ)*D *
    ∫ t in ((i:ℝ)/N)..((↑(i+1:ℕ):ℝ)/N), |poly nodes t| := by
  let c := 2*(N:ℝ)*D
  let b := (2*(i:ℝ)+1)/(2*(N:ℝ))
  have ht (y : ℝ) : arg i y = y / c + b := by norm_num [arg,c,b,N,D]; ring
  have hl : -(D:ℝ) / c + b = (i:ℝ)/N := by norm_num [c,b,N,D]; ring
  have hr : (D:ℝ) / c + b = (↑(i+1:ℕ):ℝ)/N := by norm_num [c,b,N,D]; ring
  unfold area
  simp_rw [ht]
  rw [intervalIntegral.integral_comp_div_add (fun t => |poly nodes t|)
    (show c ≠ 0 by norm_num [c,N,D]) b,hl,hr,smul_eq_mul]

theorem cosTail_neg (l : List ℤ) (j : ℕ) (t : ℝ) : cosTail j l (-t) = cosTail j l t := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => simp only [cosTail,ih,mul_neg,neg_mul,Real.cos_neg]

theorem poly_mirror (l : List ℤ) (t : ℝ) : poly l (1-t) = poly l t := by
  rw [show 1-t = -t+1 by ring,poly_period l (-t),poly,poly,cosTail_neg]

theorem half_period (l : List ℤ) :
    (∫ t in (0:ℝ)..1, |poly l t|) = 2 * ∫ t in (0:ℝ)..(1/2), |poly l t| := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/2)
    (fun t => |poly l t|) 1
  simp only [poly_mirror,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] at he
  rw [two_mul,← intervalIntegral.integral_add_adjacent_intervals
    ((poly_cont l).abs.intervalIntegrable 0 (1/2))
    ((poly_cont l).abs.intervalIntegrable _ 1),← he]

theorem area_sum :
    (∑ i ∈ range 128, area i) = (N:ℝ)*D * ∫ t in (0:ℝ)..1, |poly nodes t| := by
  simp_rw [area_eq]
  rw [← Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i => (i:ℝ)/N) (n := 128)
    (fun _ _ => (poly_cont nodes).abs.intervalIntegrable _ _),half_period]
  norm_num [N]
  ring

end PrimeGaps.Fourier.Cert
