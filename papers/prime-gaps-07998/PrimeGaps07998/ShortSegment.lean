import PrimeGaps07998.LineUniform

/-! The line estimate G^(1/6) √T + T/G^(1/6), with G = S^6. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Set Osc Real

theorem short_segment (A : ℝ) (hA : 1 ≤ A) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ (s : Line) (T K N D j j' σ S : ℝ) (a b : ℤ),
    s.Block T K N D j j' σ → 4*D/(K*N) ≤ c → 1 ≤ T → 1 ≤ S →
    (∀ t ∈ Icc (a:ℝ) b, s.Piece N D t) →
    (∀ t ∈ Icc (a:ℝ) b, s.phase t ∈ Icc (S^6/A) (A*S^6)) →
    ‖segment (sample s.phase) a b‖ ≤ C * (S*√T + T/S) := by
  obtain ⟨c,hc,hc',hw⟩ := transverse_small
  obtain ⟨V,hv,hh⟩ := coeff_bounds
  let U := max (max A V) (1/c)
  have hu : A ≤ U := le_max_of_le_left (le_max_left _ _)
  have hu' : V ≤ U := le_max_of_le_left (le_max_right _ _)
  have hu'' : 1 ≤ U*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hu₁ := hA.trans hu
  have hU : 0 < factor U := by unfold factor;positivity
  refine ⟨c,factor U,hc,hc',hU,?_⟩
  intro s T K N D j j' σ S a b H he ht hs hp hmag
  by_cases hab : a ≤ b
  · have hab' : (a:ℝ) ≤ b := Int.cast_le.mpr hab
    have w := H.width (hp _ (left_mem_Icc.mpr hab')) (hp _ (right_mem_Icc.mpr hab'))
    rcases le_total T (2*S^2) with hsmall|hbig
    · exact cost_short _ hab w ht hs hu₁ hsmall
    have hS : 0 < S := by linarith
    have hgood : ∀ t ∈ Icc (a:ℝ) b, s.Good T 2 c t :=
      fun t hx => H.good (hp t hx) he hc'
    have hreg : s.Region T (T/S^2) S U c a b := by
      refine ⟨(le_div_iff₀ (by positivity)).mpr hbig,hs,
        (div_mul_cancel₀ T (by positivity : S^2 ≠ 0)).symm,hu₁,hc,hc',hu'',hw,hgood,
        ?_,?_,w.trans (le_mul_of_one_le_left H.hT.le hu₁)⟩
      · intro t hx
        have hm := hmag t hx
        exact ⟨(div_le_div_of_nonneg_left (by positivity) (by positivity) hu).trans hm.1,
          hm.2.trans (mul_le_mul_of_nonneg_right hu (by positivity))⟩
      · intro t hx
        exact (hh _ _ _ (hgood t hx).2.1).trans hu'
    exact hreg.cancel
  · rw [Osc.segment,Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab),Finset.sum_empty,norm_zero]
    positivity

end PrimeGaps.Lines.Line
