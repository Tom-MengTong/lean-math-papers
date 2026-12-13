import PrimeGaps07998.LaplaceConstants
import PrimeGaps07998.StairMoment
import PrimeGaps07998.EulerLaplace

/-! A positive power-series difference, uniform at both ends of [0,1].
The polynomial coefficients and the moment loss are summed before L is chosen. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Finset Real
variable {N p : ℕ} {L u : ℝ}

theorem gap (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∑ k ∈ range 26, part k * (u * ∑ j ∈ range k, (1-u)^j)) ≤
    exp 8 * (1-exp (-8*u)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (8:ℝ)).sub
    (NormedSpace.expSeries_div_hasSum_exp (8*(1-u)))
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hn : 0 ≤ 8*(1-u) := mul_nonneg (by norm_num) (sub_nonneg.mpr hu')
  have le := hs.summable.sum_le_tsum (range 26) (fun k _ =>
    sub_nonneg.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn
      (by linarith : 8*(1-u) ≤ 8) k) (Nat.cast_nonneg _)))
  rw [hs.tsum_eq] at le
  rw [mul_sub,mul_one,← exp_add,show 8 + -8*u = 8*(1-u) by ring]
  refine le_trans (le_of_eq ?_) le
  refine sum_congr rfl fun k _ => ?_
  have he := geom_sum_mul_neg (1-u) k
  rw [sub_sub_cancel,mul_comm _ u] at he
  rw [he,part,mul_pow]
  ring

theorem hit_lower (hl : 0 < L) (h : L = log (N+1:ℝ)) (hp : p ∈ small N) :
    (∑ k ∈ range 26, part k * ∑ j ∈ range k, (log p/p)*(1-log p/L)^j) ≤
    exp 8 * L * hit L p := by
  have hp' := (primes N p hp).pos
  have ht : log p ≤ L := by
    rw [h]
    exact log_le_log (by positivity) ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans
      (by linarith))
  have hg := gap (div_nonneg (log_natCast_nonneg p) hl.le) ((div_le_one hl).mpr ht)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ L/p)).trans_eq (by unfold hit damp;ring))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact le_of_eq (by field_simp)

theorem moment_sum (hl : 40 ≤ L) (h : L = log (N+1:ℝ)) (k : ℕ) :
    L * (harmonic k:ℝ) - (k:ℝ)*40 ≤
      ∑ p ∈ small N, ∑ j ∈ range k, (log p/p)*(1-log p/L)^j := by
  have hh := sum_le_sum (s:=range k) fun j _ => moment hl h j
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_comm] at hh
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Nat.cast_add,
    Nat.cast_one,mul_sum,div_eq_mul_inv] using hh

theorem decay_lower (hl : 40 ≤ L) (h : L = log (N+1:ℝ)) :
    L*total - 40*budget ≤ exp 8*L*decay L (small N) := by
  have h₁ := sum_le_sum (s:=range 26) fun k _ =>
    mul_le_mul_of_nonneg_left (moment_sum hl h k) (part_nn k)
  have hp : 0 < L := by linarith
  have h₂ := sum_le_sum (s:=small N) fun p hpr => hit_lower hp h hpr
  rw [sum_comm] at h₂
  simp only [← mul_sum] at h₁ h₂
  refine le_trans ?_ (h₁.trans h₂)
  unfold total budget
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun k _ => by ring)

theorem decay_level (hl : 40 ≤ L) (h : L = log (N+1:ℝ)) (hb : 400*budget ≤ L) :
    2.656 ≤ decay L (small N) := by
  have hp : 0 < L := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos (exp_pos 8) hp)
  refine le_trans ?_ (decay_lower hl h)
  linarith only [hb,mul_le_mul_of_nonneg_right total_bound.le hp.le,
    mul_le_mul_of_nonneg_right exp_eight.2.le hp.le,hp]

end PrimeGaps.Height
