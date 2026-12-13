import PrimeGaps07998.QuotientPairs
import PrimeGaps07998.ThinRegime

/-! The three secondary terms after taking a quotient. Keep the harmonic
factor in B on the first two terms, and sum the last across B before
taking an estimate on the cut. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real

theorem scale_cancel (x D : ℝ) {B q : ℕ} (hb : 0 < B) (hq : 0 < q) (hd : 0 < D) :
    x / (B*q:ℝ) / (D/q) = x / D / B := by
  field_simp

def toll (L y z D : ℝ) (B : ℕ) :=
  (2 * exp (L/5) + 2) * (B:ℝ)⁻¹ + 2 / exp L +
    (psiSum (z/D/B) - psiSum (y/D/B))

namespace Regime
variable {L y z D : ℝ} (h : Regime L y z D)
include h

theorem factors {B q : ℕ} (hb : 0 < B) (hq : q ∈ Icc 1 (cutoff L H)) :
    0 < y/(B*q:ℝ) ∧ y/(B*q:ℝ) ≤ z/(B*q:ℝ) ∧ 1 ≤ D/q ∧
    (z/(B*q:ℝ)-y/(B*q:ℝ))*(D/q) ≤ y/(B*q:ℝ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hp := zero_lt_one.trans_le hq'
  have hb' : 0 < (B:ℝ) := by positivity
  have hx := mul_pos hb' hp
  refine ⟨div_pos h.y_pos hx,div_le_div_of_nonneg_right h.ord hx.le,
    (one_le_div hp).mpr (h.q_le hq),?_⟩
  rw [← sub_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hx]
  exact (mul_le_mul h.width (div_le_self h.d_pos.le hq')
    (div_nonneg h.d_pos.le hp.le) (exp_pos L).le).trans h.thin

theorem residue_le {B q : ℕ} (hb : 0 < B) (hq : q ∈ Icc 1 (cutoff L H)) :
    |scalePair residue y z D B q| ≤ toll L y z D B := by
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq0
  have hp := h.y_pos
  have hd := h.d_pos
  obtain ⟨hy,hz,hr,hs⟩ := h.factors hb hq
  refine (residue_abs hy hz hr hs).trans ?_
  rw [scale_cancel z D hb hq0 hd,scale_cancel y D hb hq0 hd,toll,← sub_div]
  apply add_le_add_left
  have hw : (z-y)/(B*q:ℝ) ≤ exp L/B := by
    rw [div_mul_eq_div_div]
    exact (div_le_self (div_nonneg h.length (by positivity)) hq').trans
      (div_le_div_of_nonneg_right h.width (by positivity))
  have h0 : 0 ≤ (z-y)/(B*q:ℝ) := div_nonneg h.length (by positivity)
  calc
    _ = 2*((z-y)/D)*(B:ℝ)⁻¹ + (z-y)/y*((z-y)/(B*q:ℝ)+1) := by
      field_simp
    _ ≤ 2*exp (L/5)*(B:ℝ)⁻¹ + 2 / exp L * (exp L/B+1) := by
      have hh := (div_le_div_of_nonneg_right h.width hd.le).trans h.short_ratio
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
        (mul_le_mul h.width_ratio (add_le_add_left hw 1) (by positivity) (by positivity))
    _ = _ := by field_simp; ring

theorem sum_toll (N : ℕ) (hn : (N:ℝ) ≤ exp L) (hl : log N ≤ L) :
    (∑ B ∈ Icc 1 N, toll L y z D B) ≤ 12 * exp (L/5) * (L+1) := by
  have hd := h.d_pos
  have hp := h.pos
  have h1 : 1 ≤ exp (L/5) := one_le_exp_iff.mpr (by positivity)
  have hu := div_nonneg h.y_pos.le hd.le
  have hz := div_le_div_of_nonneg_right h.ord hd.le
  have hlog := (sum_psi_diff hu hz N).trans
    (logCount_le hu hz h.upper_log (one_le_exp_iff.mpr (by positivity)))
  rw [Real.log_exp,← sub_div] at hlog
  have hl' : (harmonic N:ℝ) ≤ 1 + L := (harmonic_le_one_add_log N).trans (by linarith)
  have h2 : N*(2/exp L) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (exp_pos _)]
    linarith
  have h3 : (z-y)/D ≤ exp (L/5) :=
    (div_le_div_of_nonneg_right h.width hd.le).trans h.short_ratio
  simp only [toll,sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hl'
  simp only [Rat.cast_inv,Rat.cast_natCast] at hl'
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hl' (by positivity)) h2)
    (hlog.trans (mul_le_mul_of_nonneg_right (add_le_add_left h3 1) (by positivity)))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]

end Regime
end PrimeGaps.Sharp
