import ConicMajorant
import ConicExponents

/-! Absorb the divisor, harmonic and square-root factors, retaining a
quantified sufficient threshold. The coordinate lengths need no upper
bound. -/
open Real
namespace FourSelmer.Conic
noncomputable section
variable {m R : ℕ} [NeZero m] [NeZero R]

theorem mult_exp {m : ℕ} {Z : ℝ} (h : (m.primeFactors.card:ℝ) ≤ Z) :
    mult m ≤ exp Z := by
  have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  unfold mult
  refine (pow_le_pow_left₀ (by norm_num) ht _).trans ?_
  rw [← exp_nat_mul,mul_one]
  exact exp_le_exp.mpr h

omit [NeZero R] in
theorem factor_bound {u : ℝ} (hu : 2000 ≤ u)
    (hm : (m:ℝ) ≤ exp (503*u)) (hr : (R:ℝ) ≤ exp (3*u))
    (hd : (m.primeFactors.card:ℝ) ≤ 3*u) :
    factor m R ≤ exp (271*u) := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.one_le
  have hm' : log m ≤ 503*u := (log_le_iff_le_exp (by linarith : 0 < (m:ℝ))).mpr hm
  have hl : logCost m ≤ exp (3*u) := by unfold logCost; linarith [absorb_log hu]
  have hl0 : 0 ≤ logCost m := by unfold logCost; linarith [log_nonneg h1]
  have hs : √(m:ℝ) ≤ exp (252*u) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le, hm.trans ?_⟩
    rw [sq,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  exact coefficient_margin hu hr (mult_exp hd) hs hl (Nat.cast_nonneg _) (by unfold mult; positivity)
    (sqrt_nonneg _) hl0

theorem saving (hs : Squarefree m) {H J : ℕ} {u : ℝ} (hu : 2000 ≤ u)
    (hm : (m:ℝ) ≤ exp (503*u)) (hr : (R:ℝ) ≤ exp (3*u))
    (hd : (m.primeFactors.card:ℝ) ≤ 3*u) (hh : exp (497*u) ≤ H) (hj : exp (497*u) ≤ J) :
    discrepancy m R H J ≤ ((H:ℝ)*J/m) * exp (-200*u) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  apply le_of_mul_le_mul_left _ hp
  refine (majorant hs H J).trans ?_
  refine (mul_le_mul_of_nonneg_right (factor_bound hu hm hr hd) (by positivity)).trans ?_
  exact (dimension_margin hu hm hh hj).trans_eq (by field_simp)

#print axioms mult_exp
#print axioms factor_bound
#print axioms saving
end
end FourSelmer.Conic
