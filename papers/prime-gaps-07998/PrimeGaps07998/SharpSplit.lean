import PrimeGaps07998.CornerBound
import PrimeGaps07998.LogHit
import PrimeGaps07998.HarmonicFloor

/-! Exact signed decomposition of the quotient window. The sign convention
here is main term minus actual sum, so the normalized Δ term has positive sign. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
open scoped ArithmeticFunction

def deficit (Y Z R : ℝ) :=
  ∑ r ∈ Icc 1 ⌊R⌋₊, ((Z-Y)/r - (psiSum (Z/r) - psiSum (Y/r)))

def saw (Y Z : ℝ) := hits Y Z - (Z-Y)

def discrepancy (Y Z R : ℝ) :=
  (∑ v ∈ Icc 1 ⌊Y/R⌋₊, Λ v * saw (Y/v) (Z/v)) - log Y * saw Y Z

def rounding (R : ℝ) := (harmonic ⌊R⌋₊:ℝ) - (log R + eulerMascheroniConstant)

def residue (Y Z R : ℝ) := (Z-Y)*rounding R - logSlip Y Z + corner Y Z R

theorem deficit_eq (Y Z R : ℝ) :
    deficit Y Z R = (Z-Y)*(harmonic ⌊R⌋₊:ℝ) - (part Z R - part Y R) := by
  rw [deficit,sum_sub_distrib,sum_sub_distrib,part,part,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv]

theorem discrepancy_eq (Y Z R : ℝ) :
    discrepancy Y Z R = cutHits Y Z R - (Z-Y) * mangoldtSum ⌊Y/R⌋₊ - log Y * saw Y Z := by
  rw [discrepancy,cutHits,mangoldtSum,mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  unfold saw
  ring

theorem deficit_split {Y Z R : ℝ} (hy : 0 < Y) (hz : Y ≤ Z) (hr : 1 ≤ R) :
    deficit Y Z R =
      discrepancy Y Z R + (Z-Y)*delta (Y/R) + residue Y Z R := by
  have he := cut_identity hy.le hz hr
  rw [deficit_eq,discrepancy_eq,delta,remainder,Real.log_div hy.ne'
    (zero_lt_one.trans_le hr).ne',residue,rounding,logSlip,saw]
  linarith only [he]

theorem residue_abs {Y Z R : ℝ} (hy : 0 < Y) (hz : Y ≤ Z) (hr : 1 ≤ R)
    (hs : (Z-Y)*R ≤ Y) :
    |residue Y Z R| ≤ (Z-Y)*(2/R) + (Z-Y)/Y * (Z-Y+1) + (psiSum (Z/R) - psiSum (Y/R)) := by
  have hl : |rounding R| ≤ 2/R := Pair.floor_error hr
  have hp := sub_nonneg.mpr hz
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (corner_le hy.le hz hr hs))
  refine add_le_add ?_ ((logSlip_le hy hz).trans
    (mul_le_mul_of_nonneg_left (hits_le (hy.le.trans hz)) (div_nonneg hp hy.le)))
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hl hp

end PrimeGaps.Sharp
