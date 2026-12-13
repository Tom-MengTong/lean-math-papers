import PrimeGaps07998.Scaling

/-!
# From the remaining quantitative estimates to the prime-gap conclusion

All quantitative inputs are exposed as propositions. The public RH and
explicit formula supply RealWeil in the optional Integration target. No
instance of CrossInput or of Approximation is postulated in this project.
-/
noncomputable section
open Filter
open scoped ContDiff
namespace PrimeGaps

def outerN (x : ℝ) := cutoff (logM x) β
def outerColumn (J : ℕ) (x : ℝ) := (columnsAt (logM x) J).total

/-- Test on the Fourier side of the spectral majorant. Its scale is
independent of x. The normalization at zero equals the mass on the real axis. -/
structure Majorant (w : ℝ → ℝ) (m : ℝ → ℂ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ 2 m
  compact : HasCompactSupport m
  real_axis : ∀ t : ℝ, transform m t = ((transform m t).re : ℂ)
  dominates : ∀ t : ℝ, ‖transform (freq w) t‖ ≤ (transform m t).re
  near : (m 0).re ≤ (data w).norm + ε

/-- The smooth majorant constructed in MajorantProof is selected before
taking x large. Only its C² component is needed by the explicit formula. -/
structure SmoothEstimates (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 w
  compact : HasCompactSupport w
  insert_error : ∀ a : ℝ, 0 < a → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in atTop,
      ‖weilRHS (window w a x) - shiftedRHS (outerN x) (outerColumn J x) 1 (window w a x)‖ ≤
        logM x * ε
  majorant : ∀ ε : ℝ, 0 < ε → ∃ m : ℝ → ℂ, ContDiff ℝ ∞ m ∧ Majorant w m ε
  residual : ∀ a : ℝ, 0 < a → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ m : ℝ → ℂ, ContDiff ℝ ∞ m → Majorant w m ε → ∀ᶠ x : ℝ in atTop,
      (archResidual (outerN x) (outerColumn J x) (logM x) (dilate m (bandwidth a x))).re ≤
        logM x * ε
  outer : ∀ a t : ℝ, 0 < a → a < t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℝ in atTop, ¬hit x t →
      logM x * (a * (data w).denom - ε) ≤ ‖weilRHS (window w a x)‖

/-- The nonsmooth fixed witness is approached before the empty-window
inequality is taken back to the limit. Both errors refer to the same w. -/
def Approximation (F : TestData) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : ℝ → ℝ, SmoothEstimates w ∧
    F.denom - ε ≤ (data w).denom ∧ (data w).norm ≤ F.norm + ε

theorem Majorant.scaled {w : ℝ → ℝ} {m : ℝ → ℂ} {ε a x : ℝ} (h : Majorant w m ε)
    (ht : 0 < bandwidth a x) (t : ℝ) :
    let v := transform (dilate m (bandwidth a x)) t
    v = (v.re : ℂ) ∧ ‖transform (window w a x) t‖ ≤ v.re := by
  dsimp only
  rw [norm_window _ ht,transform_dilate _ ht, h.real_axis]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨trivial, mul_le_mul_of_nonneg_left (h.dominates _) (inv_pos.mpr ht).le⟩

theorem SmoothEstimates.upper (hr : RealWeil) (hc : CrossInput)
    {w : ℝ → ℝ} (hw : SmoothEstimates w) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ‖weilRHS (window w a x)‖ ≤
      logM x * (costCap * ((data w).norm + ε) + 2 * ε) := by
  obtain ⟨m,hms,hm⟩ := hw.majorant ε he
  obtain ⟨J,hJ,hq⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hc.eventual costBound_lt_costCap)).exists
  filter_upwards [hw.insert_error a ha J hJ ε he, hw.residual a ha J hJ ε he m hms hm,
    narrow_eventually hm.compact ha, Real.tendsto_sqrt_atTop.eventually hq,
    logM_atTop.eventually (eventually_ge_atTop (10 ^ 9)), eventually_gt_atTop 0]
    with x hI hR hn hQ hL hx
  have hl : 0 < logM x := by linarith
  have ht := bandwidth_pos ha hx hl
  have hb := hr.trace_estimate (outerN x) (outerColumn J x) (window_smooth hw.smooth a x)
    (window_compact hw.compact ht) (dilate_smooth hm.smooth _)
    (dilate_compact hm.compact ht) hn (fun t => (hm.scaled ht t).1)
    (fun t => (hm.scaled ht t).2) hl
  have h0 : (dilate m (bandwidth a x) 0).re ≤ (data w).norm + ε := by
    simpa only [dilate,mul_zero] using hm.near
  have hQ' : cost (outerN x) (logM x) (outerColumn J x) (outerColumn J x) ≤ costCap := hQ
  have hC := (mul_le_mul_of_nonneg_left h0 (mul_nonneg hl.le
    (cost_nonneg hL (outerColumn J x)))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' hl.le)
      (add_nonneg (data_norm_nonneg w) he.le))
  unfold outerN at hb hR hI hQ' hC
  linarith only [hb,hI,hR,hC]

theorem SmoothEstimates.obstruction (hr : RealWeil) (hc : CrossInput)
    {w : ℝ → ℝ} (hw : SmoothEstimates w) : Obstruction (data w) := by
  intro a t ha hat hfreq
  apply le_of_forall_pos_le_add
  intro u hu
  have he : 0 < u / 4 := by positivity
  obtain ⟨x,hem,hlo,hhi,hL⟩ := (hfreq.and_eventually
    ((hw.outer a t ha hat _ he).and
      ((hw.upper hr hc ha he).and (logM_atTop.eventually (eventually_gt_atTop 0))))).exists
  have h := (mul_le_mul_iff_right₀ hL).mp ((hlo hem).trans hhi)
  unfold costCap at *
  linarith only [h,hu]

theorem Approximation.obstruction (hr : RealWeil) (hc : CrossInput)
    {F : TestData} (hF : Approximation F) : Obstruction F := by
  intro a t ha hat hfreq
  apply le_of_forall_pos_le_add
  intro u hu
  have hd : 0 < a + costCap := add_pos ha (by norm_num [costCap])
  obtain ⟨w,hw,hden,hn⟩ := hF (u / (a + costCap)) (by positivity)
  have h := (mul_le_mul_of_nonneg_left hden ha.le).trans
    ((hw.obstruction hr hc a t ha hat hfreq).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num [costCap])))
  have he := mul_div_cancel₀ u hd.ne'
  linarith only [h,he]

theorem reduction (hr : RealWeil) (hc : CrossInput) {F : TestData}
    (hF : Approximation F) (hb : WitnessBounds F) : GapTheorem :=
  conclusion_of_obstruction hb (hF.obstruction hr hc)

end PrimeGaps
