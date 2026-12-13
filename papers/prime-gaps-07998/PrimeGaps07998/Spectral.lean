import PrimeGaps07998.Lock

/-! Arithmetic extraction from the explicit formula with the two
orientations. The residual below contains only the two pole terms and
the archimedean integral with its diagonal main term removed. -/
noncomputable section
open Complex MeasureTheory Finset
open scoped Real ArithmeticFunction
namespace PrimeGaps

def arch (k : ℝ → ℂ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ, transform k t * (gammaWeight t : ℂ)

def poles (k : ℝ → ℂ) : ℂ := transform k (I / 2) + transform k (-I / 2)

def archResidual (N : ℕ) (a : Column) (L : ℝ) (m : ℝ → ℂ) : ℂ :=
  pairTerms N a fun d e =>
    let k := translate m (shiftLog d e)
    poles k + arch k - L * m (shiftLog d e)

theorem Narrow.extract {N : ℕ} {L : ℝ} {m : ℝ → ℂ} (hm : Narrow N m)
    (hL : 0 < L) (a : Column) :
    shiftedRHS N a (-1) m =
      ↑(L * cost N L a a : ℝ) * m 0 + archResidual N a L m := by
  have he : shiftedRHS N a (-1) m = L * pairTerms N a (fun d e => m (shiftLog d e)) -
      pairTerms N a (PrimeGaps.primePair m) + archResidual N a L m := by
    unfold shiftedRHS archResidual pairTerms
    rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [neg_one_mul, ← sub_eq_add_neg, weilRHS,poles,arch,PrimeGaps.primePair,shiftLog]
    ring
  rw [he,hm.diagonal,hm.prime_total hL,cost]
  push_cast
  ring

theorem RealWeil.trace_estimate (hr : RealWeil) (N : ℕ) (a : Column) {k m : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    (hm : ContDiff ℝ 2 m) (hd : HasCompactSupport m) (hn : Narrow N m)
    (hreal : ∀ t : ℝ, transform m t = ((transform m t).re : ℂ))
    (hmajor : ∀ t : ℝ, ‖transform k t‖ ≤ (transform m t).re)
    {L : ℝ} (hL : 0 < L) :
    ‖weilRHS k‖ ≤ L * cost N L a a * (m 0).re + (archResidual N a L m).re +
      ‖weilRHS k - shiftedRHS N a 1 k‖ := by
  have h := hr.compare N a hk hc hm hd hreal hmajor
  rw [hn.extract hL] at h
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  apply le_trans _ (add_le_add_left h _)
  rw [add_comm]
  simpa only [sub_add_cancel] using norm_add_le (weilRHS k - shiftedRHS N a 1 k)
    (shiftedRHS N a 1 k)

end PrimeGaps
