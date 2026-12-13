import PrimeGaps07998.PoleIntegral
import PrimeGaps07998.GammaDiagonal

/-! Each pole yields one factor with a full denominator, and a second
factor with none. This orientation matters near the upper cutoff. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Finset Complex

theorem amp_pair {d e : ℕ} (hd : 0 < d) (he : 0 < e) (a : Column) :
    ‖amp a d * amp a e‖ * (Real.sqrt d / Real.sqrt e) = |a d| * (|a e| / e) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  simp only [amp,norm_mul,norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp
  rw [Real.sq_sqrt he'.le]

theorem pole_pair {m : ℝ → ℂ} (hm : Test m) {T : ℝ} (ht : 1 ≤ T)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (a : Column) :
    ‖amp a d * amp a e * poles (translate (dilate m T) (shiftLog d e))‖ ≤
      poleCost m / T * (|a d| * (|a e| / e) + |a e| * (|a d| / d)) := by
  obtain ⟨h₁,h₂⟩ := pole_translate hd he (dilate m T)
  rw [norm_mul,poles]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [h₁,h₂,← amp_pair hd he,← amp_pair he hd,mul_comm (amp a e) (amp a d)]
  have ha := hm.pole_bound ht (show ‖I/2‖ ≤ 1 by norm_num)
  have hb := hm.pole_bound ht (show ‖-I/2‖ ≤ 1 by norm_num)
  have hi : 0 ≤ Real.sqrt d / Real.sqrt e := by positivity
  have hj : 0 ≤ Real.sqrt e / Real.sqrt d := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha hi)
    (mul_le_mul_of_nonneg_right hb hj)) (norm_nonneg _)).trans_eq (by ring)

def weightedMass (N : ℕ) (a : Column) := ∑ d ∈ Icc 1 N, |a d| / d

theorem abs_total (N : ℕ) (a : Column) :
    (∑ d ∈ Icc 1 N, |a d|) ≤ N * weightedMass N a := by
  rw [weightedMass,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  rw [← mul_div_assoc,le_div_iff₀ hd', mul_comm (|a d|)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hd).2) (abs_nonneg _)

theorem pair_bound (N : ℕ) (a : Column) :
    (∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (|a d| * (|a e| / e) + |a e| * (|a d| / d))) ≤
      2*N*(harm N a a * (harmonic N : ℝ)) := by
  have hw : 0 ≤ weightedMass N a :=
    sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hh : 0 ≤ (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  have hh' : weightedMass N a ^ 2 ≤ harm N a a * (harmonic N:ℝ) := by
    have ht := pow_le_pow_left₀ hw (weighted_sum_le N a) 2
    rwa [mul_pow,Real.sq_sqrt (harm_positive N a),Real.sq_sqrt hh] at ht
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  change (∑ d ∈ Icc 1 N, |a d|) * weightedMass N a +
    (∑ d ∈ Icc 1 N, |a d|) * weightedMass N a ≤ _
  linarith only [mul_le_mul_of_nonneg_right (abs_total N a) hw,
    mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg N)]

theorem pole_trace_bound {m : ℝ → ℂ} (hm : Test m) {T : ℝ} (ht : 1 ≤ T)
    (N : ℕ) (a : Column) :
    (poleTrace N a (dilate m T)).re ≤
      poleCost m / T * (2*N*(harm N a a * (harmonic N:ℝ))) := by
  have hp := div_nonneg (poleCost_pos m) (zero_le_one.trans ht)
  refine (re_le_norm _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (pair_bound N a) hp))
  rw [poleTrace,pairTerms,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  exact pole_pair hm ht (mem_Icc.mp hd).1 (mem_Icc.mp he).1 a

end PrimeGaps
