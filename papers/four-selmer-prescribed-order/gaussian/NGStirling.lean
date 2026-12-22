import Mathlib.Analysis.SpecialFunctions.Stirling

/-! A logarithmic remainder with an explicit bound from Robbins' step estimate. -/
open Real Filter Stirling
noncomputable section
namespace FourSelmer.Gaussian

theorem log_stirling {n : ℕ} (hn : 0 < n) :
    |log (stirlingSeq n) - log (√π)| ≤ 1/(12*(n:ℝ)) := by
  have hp : 0 < √π := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp (sqrt_pi_le_stirlingSeq hn.ne')))]
  have step (k : ℕ) (hk : n ≤ k) :
      log (stirlingSeq n) - log (stirlingSeq k) ≤
      1/(12*(n:ℝ)) - 1/(12*(k:ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have h₀ : 0 < (k:ℝ) := by exact_mod_cast hn.trans_le h
      have e := log_stirlingSeq_sdiff_le k
      rw [show 1/(12*(k:ℝ)*(k+1)) = 1/(12*(k:ℝ))-1/(12*((k:ℝ)+1)) by
        field_simp; ring] at e
      push_cast
      linarith
  have t := tendsto_stirlingSeq_sqrt_pi.log hp.ne'
  refine le_of_tendsto (tendsto_const_nhds.sub t) ?_
  filter_upwards [eventually_ge_atTop n] with k h
  exact (step k h).trans (sub_le_self _ (by positivity))

#print axioms log_stirling
end FourSelmer.Gaussian
