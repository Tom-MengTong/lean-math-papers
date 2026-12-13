import PrimeGaps07998.AngularTrace
import PrimeGaps07998.ColumnEnergy

/-! A weighted second derivative eliminates all off-diagonal terms in
the upper estimate. Both narrowness conditions will follow from compact
support with the same bandwidth and the same coefficient cutoff. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Complex Finset

theorem angular_diagonal {N : ℕ} {m : ℝ → ℂ} {T : ℝ} (ht : 0 < T) (hm : Test m)
    (h₀ : Narrow N (dilate m T)) (h₂ : Narrow N (dilate (deriv (deriv m)) T))
    (A : ℝ) (a : Column) :
    pairTerms N a (fun d e => angular (translate (dilate m T) (shiftLog d e)) (qWeight A T)) =
    A * (↑(harm N a a) * m 0) - ↑(harm N a a) * deriv (deriv m) 0 := by
  have he : pairTerms N a (fun d e =>
      angular (translate (dilate m T) (shiftLog d e)) (qWeight A T)) =
      A * pairTerms N a (fun d e => dilate m T (shiftLog d e)) -
        pairTerms N a (fun d e => dilate (deriv (deriv m)) T (shiftLog d e)) := by
    unfold pairTerms
    rw [Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [hm.shifted_q ht]
    ring
  rw [he,h₀.diagonal,h₂.diagonal]
  simp only [dilate,mul_zero]

theorem gamma_upper {N : ℕ} {m : ℝ → ℂ} {T A : ℝ} (ht : 0 < T) (hm : Test m)
    (h₀ : Narrow N (dilate m T)) (h₂ : Narrow N (dilate (deriv (deriv m)) T))
    (hp : ∀ t, 0 ≤ (rt (dilate m T) t).re) (hc : Continuous gammaWeight)
    (ha : 0 ≤ A) (hb : ∀ t, |gammaWeight t| ≤ qWeight A T t) (a : Column) :
    (pairTerms N a (fun d e => arch (translate (dilate m T) (shiftLog d e)))).re ≤
      harm N a a * (A * (m 0).re - (deriv (deriv m) 0).re) := by
  have h := angular_mono (fun q => ((hm.scale ht).shift q).weighted_int hc hb)
    (fun q => ((hm.scale ht).shift q).weighted_q ha T)
    (fun t => (le_abs_self _).trans (hb t)) hp N a
  simp only [angular_gamma] at h
  rw [angular_diagonal ht hm h₀ h₂] at h
  refine h.trans_eq ?_
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  ring

def poleTrace (N : ℕ) (a : Column) (k : ℝ → ℂ) :=
  pairTerms N a (fun d e => poles (translate k (shiftLog d e)))

theorem arch_residual_split {N : ℕ} {k : ℝ → ℂ} (hk : Narrow N k) (a : Column) (L : ℝ) :
    (archResidual N a L k).re = (poleTrace N a k).re +
      (pairTerms N a (fun d e => arch (translate k (shiftLog d e)))).re -
      L * (harm N a a * (k 0).re) := by
  have he : archResidual N a L k = poleTrace N a k +
      pairTerms N a (fun d e => arch (translate k (shiftLog d e))) -
        L * pairTerms N a (fun d e => k (shiftLog d e)) := by
    unfold archResidual poleTrace pairTerms
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by dsimp; ring
  rw [he,hk.diagonal]
  simp only [sub_re,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem arch_split_bound {N : ℕ} {m : ℝ → ℂ} {T L C : ℝ} (ht : 0 < T) (hm : Test m)
    (h₀ : Narrow N (dilate m T)) (h₂ : Narrow N (dilate (deriv (deriv m)) T))
    (hp : ∀ t, 0 ≤ (rt (dilate m T) t).re) (hc : Continuous gammaWeight)
    (ha : 0 ≤ L + C) (hb : ∀ t, |gammaWeight t| ≤ qWeight (L+C) T t) (a : Column) :
    (archResidual N a L (dilate m T)).re ≤ (poleTrace N a (dilate m T)).re +
      harm N a a * (C * (m 0).re - (deriv (deriv m) 0).re) := by
  rw [arch_residual_split h₀,show dilate m T 0 = m 0 by simp [dilate]]
  linarith only [gamma_upper ht hm h₀ h₂ hp hc ha hb a]

end PrimeGaps
