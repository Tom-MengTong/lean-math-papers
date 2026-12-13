import PrimeGaps07998.AnalyticInputs
import PrimeGaps07998.PoleSum
import PrimeGaps07998.ColumnEnergy

/-! Archimedean residual for the original column, with J held fixed.
The loss N H_N from both poles fits inside the bandwidth. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Filter
open scoped ContDiff

theorem eventually_fit {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ bandwidth a x ∧ Real.log (bandwidth a x) ≤ logM x ∧
      ↑(outerN x) * (harmonic (outerN x) : ℝ) ≤ bandwidth a x := by
  have h := (tendsto_exp_mul_div_rpow_atTop 2 (1 - β) (by norm_num [β])).comp logM_atTop
  filter_upwards [eventually_gt_atTop 0, logM_atTop.eventually (eventually_ge_atTop 1),
    logM_atTop.eventually (eventually_ge_atTop (1/a)), bandwidth_dominates ha zero_lt_one,
    h.eventually (eventually_ge_atTop (2*a))] with x hx hl ha' ht he
  have hl' : 0 < logM x := zero_lt_one.trans_le hl
  have hb : 1 ≤ bandwidth a x := by
    rw [one_mul] at ht
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans ht
  refine ⟨hb,Real.log_le_log (zero_lt_one.trans_le hb) ?_,?_⟩
  · exact div_le_self (Real.sqrt_nonneg _) (by rwa [mul_comm,← div_le_iff₀ ha])
  simp only [Function.comp_apply,Real.rpow_two] at he
  have hp := mul_le_mul_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos hl')).mp he)
    (Real.exp_pos (β * logM x)).le
  rw [← Real.exp_add,show (1 - β) * logM x + β * logM x = logM x by ring] at hp
  rw [show Real.exp (logM x) = Real.sqrt x from Real.exp_log (Real.sqrt_pos.mpr hx)] at hp
  have hN : 0 < outerN x := cutoff_pos hl'.le (by norm_num [β])
  have hn : (outerN x:ℝ) ≤ Real.exp (β * logM x) := Nat.floor_le (Real.exp_pos _).le
  have hk := Real.log_le_log (by exact_mod_cast hN) hn
  rw [Real.log_exp] at hk
  have hh : (harmonic (outerN x) : ℝ) ≤ 2*logM x := by
    apply (harmonic_le_one_add_log _).trans
    norm_num [β] at hk
    linarith
  rw [bandwidth,le_div_iff₀ (mul_pos ha hl')]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (outerN x))).trans
    (mul_le_mul_of_nonneg_right hn (by positivity)))
    (mul_pos ha hl').le).trans (le_trans (by exact le_of_eq (by ring)) hp)

def archCost (m : ℝ → ℂ) (C : ℝ) :=
  2 * poleCost m + |C * (m 0).re - (deriv (deriv m) 0).re|

theorem archCost_nonneg (m : ℝ → ℂ) (C : ℝ) : 0 ≤ archCost m C :=
  add_nonneg (mul_nonneg (by norm_num) (poleCost_pos m)) (abs_nonneg _)

theorem arch_total_bound {N : ℕ} {m : ℝ → ℂ} {T L C : ℝ} (ht : 1 ≤ T) (hm : Test m)
    (h₀ : Narrow N (dilate m T)) (h₂ : Narrow N (dilate (deriv (deriv m)) T))
    (hp : ∀ t, 0 ≤ (rt (dilate m T) t).re) (hc : Continuous gammaWeight)
    (ha : 0 ≤ L + C) (hb : ∀ t, |gammaWeight t| ≤ qWeight (L+C) T t)
    (hn : N * (harmonic N:ℝ) ≤ T) (a : Column) :
    (archResidual N a L (dilate m T)).re ≤ harm N a a * archCost m C := by
  have ht' := zero_lt_one.trans_le ht
  refine (arch_split_bound ht' hm h₀ h₂ hp hc ha hb a).trans ?_
  rw [archCost,mul_add]
  refine add_le_add ((pole_trace_bound hm ht N a).trans ?_)
    (mul_le_mul_of_nonneg_left (le_abs_self _) (harm_positive _ _))
  rw [div_mul_eq_mul_div,div_le_iff₀ ht']
  linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg (poleCost_pos m) (harm_positive N a))]

theorem residual_of_gamma (hg : GammaControl) : Residual := by
  obtain ⟨hc,C,hC,hg⟩ := hg
  intro w _ a ha J hJ ε he m hd hm
  filter_upwards [narrow_eventually hm.compact ha,narrow_eventually hm.compact.deriv.deriv ha,
    eventually_fit ha,logM_atTop.eventually (eventually_ge_atTop 100),
    logM_atTop.eventually (eventually_ge_atTop (columnBound J * archCost m C / ε))]
    with x h₀ h₂ hfit hL hcost
  obtain ⟨ht,hl,hn⟩ := hfit
  have hp : ∀ t, 0 ≤ (rt (dilate m (bandwidth a x)) t).re :=
    fun t => (norm_nonneg _).trans (hm.scaled (zero_lt_one.trans_le ht) t).2
  have hb : ∀ t, |gammaWeight t| ≤ qWeight (logM x + C) (bandwidth a x) t :=
    fun t => (hg _ ht t).trans (add_le_add_left (add_le_add_left hl _) _)
  exact (arch_total_bound ht ⟨hd,hm.compact⟩ h₀ h₂ hp hc (by linarith) hb hn _).trans
    ((mul_le_mul_of_nonneg_right (total_harm hL hJ) (archCost_nonneg _ _)).trans
      ((div_le_iff₀ he).mp hcost))

end PrimeGaps
