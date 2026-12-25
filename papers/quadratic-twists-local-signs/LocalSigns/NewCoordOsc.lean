import LocalSigns.Interfaces4b
import LocalSigns.Elimination

set_option autoImplicit false

/-!
# Eliminating the surviving directions

The zero-measure estimate for a past-measurable direction is applied successively
to the remaining subspaces. This gives the simultaneous statement needed in
Proposition 6.1.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace NewCoordOsc

/-- The step function on `[s₀, s₁)` with `N` equal pieces, `+1` on the pieces in `σ` and `-1` on
the others, `0` outside `[s₀, s₁)`. -/
def stepFn (s₀ s₁ : ℝ) (N : ℕ) (σ : Finset ℕ) (t : ℝ) : ℝ :=
  if t ∈ Ico s₀ s₁ then (if ⌊(t - s₀) / ((s₁ - s₀) / N)⌋₊ ∈ σ then 1 else -1) else 0

theorem measurable_stepFn (s₀ s₁ : ℝ) (N : ℕ) (σ : Finset ℕ) :
    Measurable (stepFn s₀ s₁ N σ) := by
  unfold stepFn
  refine Measurable.ite measurableSet_Ico ?_ measurable_const
  refine Measurable.ite ?_ measurable_const measurable_const
  have hf : Measurable (fun t : ℝ => ⌊(t - s₀) / ((s₁ - s₀) / N)⌋₊) :=
    Nat.measurable_floor.comp ((measurable_id.sub measurable_const).div_const _)
  exact hf MeasurableSet.of_discrete

theorem abs_stepFn_le (s₀ s₁ : ℝ) (N : ℕ) (σ : Finset ℕ) (t : ℝ) :
    |stepFn s₀ s₁ N σ t| ≤ 1 := by
  unfold stepFn
  split_ifs <;> simp

theorem stepFn_eq_zero (s₀ s₁ : ℝ) (N : ℕ) (σ : Finset ℕ) {t : ℝ} (ht : t ∉ Ico s₀ s₁) :
    stepFn s₀ s₁ N σ t = 0 := by
  unfold stepFn
  rw [ite_eq_right_iff.2 fun h : t ∈ Ico s₀ s₁ => absurd h ht]

theorem support_stepFn_subset (s₀ s₁ : ℝ) (N : ℕ) (σ : Finset ℕ) :
    Function.support (stepFn s₀ s₁ N σ) ⊆ Icc s₀ s₁ := by
  intro (t : ℝ) (ht : stepFn s₀ s₁ N σ t ≠ 0)
  by_contra hc
  exact ht (stepFn_eq_zero s₀ s₁ N σ fun h : t ∈ Ico s₀ s₁ => hc (Ico_subset_Icc_self h))

theorem hasCompactSupport_stepFn (s₀ s₁ : ℝ) (N : ℕ) (σ : Finset ℕ) :
    HasCompactSupport (stepFn s₀ s₁ N σ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_stepFn_subset s₀ s₁ N σ)

/-- The supremum over step functions: for `g` continuous, bounds on all `∫ h g` with step
functions `h` bound `∫_{s₀}^{s₁} |g|`. -/
theorem integral_abs_le_of_step {g : ℝ → ℝ} (hg : Continuous g) {s₀ s₁ M : ℝ} (hs : s₀ < s₁)
    (H : ∀ (N : ℕ) (σ : Finset ℕ), |∫ t : ℝ, stepFn s₀ s₁ N σ t * g t| ≤ M) :
    ∫ t in Icc s₀ s₁, |g t| ≤ M := by
  have hL : 0 < s₁ - s₀ := sub_pos.2 hs
  have hgi : IntegrableOn (fun t : ℝ => |g t|) (Icc s₀ s₁) volume :=
    hg.abs.integrableOn_Icc
  refine le_of_forall_pos_le_add fun (ε : ℝ) (hε : 0 < ε) => ?_
  set ε' : ℝ := ε / (2 * (s₁ - s₀)) with hε'def
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) ε' hε'
  obtain ⟨N, hN⟩ := exists_nat_gt ((s₁ - s₀) / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos hL hδ) hN
  set w : ℝ := (s₁ - s₀) / N with hwdef
  have hw : 0 < w := div_pos hL hNpos
  have hwδ : w < δ := by
    rw [hwdef, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  set σ : Finset ℕ := (Finset.range N).filter (fun k : ℕ => 0 ≤ g (s₀ + k * w)) with hσdef
  -- pointwise comparison
  have hpt : ∀ t ∈ Ico s₀ s₁, |g t| - 2 * ε' ≤ stepFn s₀ s₁ N σ t * g t := by
    intro (t : ℝ) (ht : t ∈ Ico s₀ s₁)
    set a : ℝ := (t - s₀) / w with hadef
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.2 ht.1) hw.le
    set k : ℕ := ⌊a⌋₊ with hkdef
    have hk1 : (k : ℝ) * w ≤ t - s₀ := (le_div_iff₀ hw).1 (Nat.floor_le ha0)
    have hk2 : t - s₀ < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one a)
    have hkN : k < N := by
      rw [hkdef, Nat.floor_lt ha0, hadef, div_lt_iff₀ hw]
      have e : (N : ℝ) * w = s₁ - s₀ := by rw [hwdef]; field_simp
      linarith [ht.2]
    set u : ℝ := s₀ + k * w with hudef
    have hu : u ∈ Icc s₀ s₁ := ⟨by
        have : (0 : ℝ) ≤ k * w := mul_nonneg (Nat.cast_nonneg k) hw.le
        linarith, by linarith [ht.2]⟩
    have hdist : dist t u < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith
    have hgu : |g t - g u| < ε' := by
      have := hδg t (Ico_subset_Icc_self ht) u hu hdist
      rwa [Real.dist_eq] at this
    have hstep : stepFn s₀ s₁ N σ t = if 0 ≤ g u then 1 else -1 := by
      unfold stepFn
      rw [ite_eq_left ht]
      have e : ⌊(t - s₀) / ((s₁ - s₀) / N)⌋₊ = k := rfl
      rw [e]
      by_cases hgu0 : 0 ≤ g u
      · have hkσ : k ∈ σ := by
          rw [hσdef, Finset.mem_filter]
          exact ⟨Finset.mem_range.2 hkN, hgu0⟩
        simp only [hkσ, hgu0, ite_true]
      · have hkσ : k ∉ σ := by
          rw [hσdef, Finset.mem_filter]
          exact fun hk : k ∈ Finset.range N ∧ 0 ≤ g (s₀ + k * w) => hgu0 hk.2
        simp only [hkσ, hgu0, ite_false]
    rw [hstep]
    rw [abs_lt] at hgu
    by_cases hgu0 : 0 ≤ g u
    · rw [ite_eq_left hgu0, one_mul]
      rcases le_or_gt 0 (g t) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    · rw [ite_eq_right_iff.2 fun h : 0 ≤ g u => absurd h hgu0]
      have hgu0' : g u < 0 := not_le.1 hgu0
      rcases le_or_gt 0 (g t) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
  -- integrate
  have hsi : IntegrableOn (fun t : ℝ => stepFn s₀ s₁ N σ t * g t) (Icc s₀ s₁) volume := by
    refine Integrable.mono' hgi ((measurable_stepFn s₀ s₁ N σ).mul
      hg.measurable).aestronglyMeasurable (ae_of_all _ fun t : ℝ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_stepFn_le s₀ s₁ N σ t)
  have h1 : ∫ t : ℝ, stepFn s₀ s₁ N σ t * g t = ∫ t in Ico s₀ s₁, stepFn s₀ s₁ N σ t * g t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro (t : ℝ) (ht : t ∉ Ico s₀ s₁)
    rw [stepFn_eq_zero s₀ s₁ N σ ht, zero_mul]
  have h2 : ∫ t in Ico s₀ s₁, (|g t| - 2 * ε') ≤ ∫ t in Ico s₀ s₁, stepFn s₀ s₁ N σ t * g t :=
    setIntegral_mono_on ((hgi.mono_set Ico_subset_Icc_self).sub (integrableOn_const
      (by simp))) (hsi.mono_set Ico_subset_Icc_self) measurableSet_Ico hpt
  have h3 : ∫ t in Ico s₀ s₁, (|g t| - 2 * ε') =
      (∫ t in Icc s₀ s₁, |g t|) - 2 * ε' * (s₁ - s₀) := by
    rw [integral_sub (hgi.mono_set Ico_subset_Icc_self) (integrableOn_const (by simp)),
      setIntegral_const, ← integral_Icc_eq_integral_Ico]
    simp [hL.le]
    ring
  have h4 : ∫ t : ℝ, stepFn s₀ s₁ N σ t * g t ≤ M := (le_abs_self _).trans (H N σ)
  have h5 : 2 * ε' * (s₁ - s₀) = ε := by
    rw [hε'def]; field_simp
  linarith

/-- The step-function supremum in the form of `Lemma_6_3`: a lower Lebesgue integral. -/
theorem lintegral_le_of_step {g : ℝ → ℝ} (hg : Continuous g) {s₀ s₁ M : ℝ} (hs : s₀ < s₁)
    (H : ∀ (N : ℕ) (σ : Finset ℕ), |∫ t : ℝ, stepFn s₀ s₁ N σ t * g t| ≤ M) :
    ∫⁻ t in Icc s₀ s₁, (‖g t‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
  have h1 := integral_abs_le_of_step hg hs H
  have hgi : IntegrableOn g (Icc s₀ s₁) volume := hg.integrableOn_Icc
  have h2 := ofReal_integral_norm_eq_lintegral_eNorm hgi
  simp only [Real.norm_eq_abs, eNorm_eq_nnNorm] at h2
  rw [← h2]
  exact ENNReal.ofReal_le_ofReal h1

/-- Dilated test functions `a ψ(a s)` are tests. -/
theorem isTest_dilate {ψ : ℝ → ℝ} (hψ : IsTest ψ) {a : ℝ} (ha : a ≠ 0) :
    IsTest (fun s : ℝ => a * ψ (a * s)) := by
  refine ⟨contDiff_const.mul (hψ.1.comp (contDiff_const.mul contDiff_id)), ?_⟩
  have h : HasCompactSupport (fun s : ℝ => ψ (a • s)) := hψ.2.comp_smul ha
  exact h.mul_left

/-- The reflection `w ↦ ψ(-w)` of a test is a test. -/
theorem isTest_reflect {ψ : ℝ → ℝ} (hψ : IsTest ψ) : IsTest (fun w : ℝ => ψ (-w)) := by
  have := (testClosure ψ hψ).2.2.1 0
  simpa using this

/-- `Λ_{ψ(t - ·)}(z) = e^{tz} Λ_{ψ(-·)}(z)`. -/
theorem testLaplace_translate_reflect (ψ : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    testLaplace (fun v : ℝ => ψ (t - v)) z =
      Complex.exp ((t : ℂ) * z) * testLaplace (fun w : ℝ => ψ (-w)) z := by
  have e : (fun v : ℝ => ψ (t - v)) = fun v : ℝ => ψ (-(v + (-t))) := by
    funext (v : ℝ)
    congr 1
    ring
  rw [e]
  refine (LaplaceFunction.testLaplace_translate (fun w : ℝ => ψ (-w)) (-t) z).trans ?_
  congr 2
  push_cast
  ring

/-- Pairings with translates are continuous in the translation. -/
theorem continuous_lapPair_translate {G : ℂ → ℂ} (hG : LaplaceAdmissible G) {ψ : ℝ → ℝ}
    (hψ : IsTest ψ) : Continuous (fun t : ℝ => lapPair G 1 (fun v : ℝ => ψ (t - v))) := by
  set ψr : ℝ → ℝ := fun w : ℝ => ψ (-w) with hψrdef
  have hψr : IsTest ψr := isTest_reflect hψ
  have hFc : Continuous (fun s : ℝ => G (((1 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    hG.1.continuousOn.comp_continuous (by fun_prop) (fun s : ℝ => by simp)
  have hΛc : Continuous (fun s : ℝ => testLaplace ψr (((1 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    (testLaplaceEntire ψr hψr).continuous.comp (by fun_prop)
  have hint := lapPairIntegrable G hG ψr hψr 1 one_pos
  have e : (fun t : ℝ => lapPair G 1 (fun v : ℝ => ψ (t - v))) = fun t : ℝ =>
      (1 / (2 * π) : ℂ) * ∫ s : ℝ, G (((1 : ℝ) : ℂ) + (s : ℂ) * I) *
        (Complex.exp ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)) *
          testLaplace ψr (((1 : ℝ) : ℂ) + (s : ℂ) * I)) := by
    funext (t : ℝ)
    unfold lapPair
    simp_rw [testLaplace_translate_reflect ψ t]
    rfl
  rw [e]
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun t₀ : ℝ => ?_)
  refine continuousAt_of_dominated (bound := fun s : ℝ => Real.exp (t₀ + 1) *
      ‖G (((1 : ℝ) : ℂ) + (s : ℂ) * I) * testLaplace ψr (((1 : ℝ) : ℂ) + (s : ℂ) * I)‖)
    ?_ ?_ (hint.norm.const_mul _) ?_
  · refine Eventually.of_forall fun t : ℝ => ?_
    have hec : Continuous (fun s : ℝ => Complex.exp ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I))) := by
      fun_prop
    exact (hFc.mul (hec.mul hΛc)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with (t : ℝ) ht
    refine ae_of_all _ fun s : ℝ => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)).re = t := by simp
    rw [hre]
    have : Real.exp t ≤ Real.exp (t₀ + 1) := Real.exp_le_exp.2 (by linarith)
    have h0 : 0 ≤ ‖G (((1 : ℝ) : ℂ) + (s : ℂ) * I)‖ *
        ‖testLaplace ψr (((1 : ℝ) : ℂ) + (s : ℂ) * I)‖ := by positivity
    nlinarith
  · exact ae_of_all _ fun s : ℝ => by fun_prop

/-- A bounded measurable function with compact support, times a continuous function, is
integrable. -/
theorem integrable_mul_continuous {h : ℝ → ℝ} (hhm : Measurable h) {C : ℝ}
    (hC : ∀ t : ℝ, |h t| ≤ C) (hhs : HasCompactSupport h) {k : ℝ → ℂ} (hk : Continuous k) :
    Integrable (fun t : ℝ => (h t : ℂ) * k t) volume := by
  obtain ⟨B, hB⟩ := hhs.isCompact.exists_bound_of_continuousOn hk.continuousOn
  have hint : Integrable ((tsupport h).indicator (fun _ : ℝ => C * B)) volume :=
    (integrable_indicator_iff (isClosed_tsupport h).measurableSet).2
      (integrableOn_const hhs.isCompact.measure_lt_top.ne)
  refine Integrable.mono' hint ((Complex.measurable_ofReal.comp hhm).mul
    hk.measurable).aestronglyMeasurable (ae_of_all _ fun t : ℝ => ?_)
  by_cases ht : t ∈ tsupport h
  · rw [indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hC t) (hB t ht) (norm_nonneg _) ((abs_nonneg _).trans (hC t))
  · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht]
    simp

/-- `PairingIntegralSwap` for the pairings `dirPair`: `⟨Y_c, ∫ h(t) ψ(t - ·) dt⟩ =
∫ h(t) ⟨Y_c, ψ(t - ·)⟩ dt`. -/
theorem dirPair_integral_swap {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (F : Fin m → ℂ → ℂ)
    (hF : ∀ (j : Fin m) (l : Fin (r j)), LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * F j z))
    (c : (j : Fin m) → Fin (r j) → ℂ) {ψ h : ℝ → ℝ} (hψ : IsTest ψ) (hhm : Measurable h) {C : ℝ}
    (hC : ∀ t : ℝ, |h t| ≤ C) (hhs : HasCompactSupport h) :
    dirPair r θ F c (fun v : ℝ => ∫ t : ℝ, h t * ψ (t - v)) =
      ∫ t : ℝ, h t * dirPair r θ F c (fun v : ℝ => ψ (t - v)) := by
  have hcont : ∀ (j : Fin m) (l : Fin (r j)), Continuous (fun t : ℝ =>
      c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v))) :=
    fun (j : Fin m) (l : Fin (r j)) =>
      continuous_const.mul (continuous_lapPair_translate (hF j l) hψ)
  have hreal : ∀ (j : Fin m) (l : Fin (r j)), Integrable (fun t : ℝ => h t *
      (c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v))).re)
      volume := by
    intro (j : Fin m) (l : Fin (r j))
    have hi := (integrable_mul_continuous hhm hC hhs (hcont j l)).re
    refine hi.congr (ae_of_all _ fun t : ℝ => ?_)
    exact Complex.re_ofReal_mul _ _
  have hterm : ∀ (j : Fin m) (l : Fin (r j)),
      (c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1
        (fun v : ℝ => ∫ t : ℝ, h t * ψ (t - v))).re =
      ∫ t : ℝ, h t * (c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1
        (fun v : ℝ => ψ (t - v))).re := by
    intro (j : Fin m) (l : Fin (r j))
    have hswap := (pairingIntegralSwap (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) (hF j l) ψ h hψ hhm
      ⟨C, hC⟩ hhs).2
    have hi := integrable_mul_continuous hhm hC hhs (hcont j l)
    rw [← hswap, ← integral_const_mul]
    calc (∫ t : ℝ, c j l * ((h t : ℂ) *
            lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v)))).re
        = (∫ t : ℝ, (h t : ℂ) * (c j l *
            lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v)))).re := by
          congr 2
          funext (t : ℝ)
          ring
      _ = ∫ t : ℝ, ((h t : ℂ) * (c j l *
            lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v)))).re :=
          (integral_re hi).symm
      _ = _ := by
          congr 1
          funext (t : ℝ)
          exact Complex.re_ofReal_mul _ _
  unfold dirPair
  have hsum : ∀ t : ℝ, h t * ∑ j : Fin m, ∑ l : Fin (r j),
      (c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v))).re =
      ∑ j : Fin m, ∑ l : Fin (r j), h t *
      (c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 (fun v : ℝ => ψ (t - v))).re := by
    intro (t : ℝ)
    simp_rw [Finset.mul_sum]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun (j : Fin m) _ => integrable_finsetSum _ fun (l : Fin (r j)) _ =>
    hreal j l]
  refine Finset.sum_congr rfl fun (j : Fin m) _ => ?_
  rw [integral_finsetSum _ fun (l : Fin (r j)) _ => hreal j l]
  exact Finset.sum_congr rfl fun (l : Fin (r j)) _ => hterm j l

/-- The deterministic core of `hkill`: bounds on the constraints of one step bound
`∫_{s₀}^{s₁} |⟨Y_c, ψ_n(t - ·)⟩| dt`, for every `n`. -/
theorem lintegral_le_of_constraints {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (F : Fin m → ℂ → ℂ)
    (hF : ∀ (j : Fin m) (l : Fin (r j)), LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * F j z))
    (c : (j : Fin m) → Fin (r j) → ℂ) {ψ : ℝ → ℝ} (hψ : IsTest ψ) {s₀ s₁ M : ℝ} (hs : s₀ < s₁)
    (n : ℕ)
    (H : ∀ (N : ℕ) (σ : Finset ℕ), |dirPair r θ F c (fun v : ℝ =>
      ∫ t : ℝ, stepFn s₀ s₁ N σ t * ((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v))))| ≤ M) :
    ∫⁻ t in Icc s₀ s₁, (‖dirPair r θ F c
      (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
  have hψn : IsTest (fun s : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * s)) :=
    isTest_dilate hψ (pow_ne_zero n two_ne_zero)
  have hg : Continuous (fun t : ℝ => dirPair r θ F c
      (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))) := by
    unfold dirPair
    refine continuous_finsetSum _ fun (j : Fin m) _ => continuous_finsetSum _
      fun (l : Fin (r j)) _ => ?_
    have hc := continuous_lapPair_translate (hF j l) hψn
    beta_reduce at hc
    exact Complex.continuous_re.comp (continuous_const.mul hc)
  refine lintegral_le_of_step hg hs fun (N : ℕ) (σ : Finset ℕ) => ?_
  have e := dirPair_integral_swap r θ F hF c hψn (measurable_stepFn s₀ s₁ N σ)
    (abs_stepFn_le s₀ s₁ N σ) (hasCompactSupport_stepFn s₀ s₁ N σ)
  beta_reduce at e
  rw [← e]
  exact H N σ

/-! ### The constraint tests -/

/-- A nonnegative mollifier with integral `1`, vanishing outside `(-ε, ε)`. -/
theorem exists_mollifier {ε : ℝ} (hε : 0 < ε) : ∃ ψ : ℝ → ℝ, IsTest ψ ∧ (∀ v : ℝ, 0 ≤ ψ v) ∧
    (∫ v : ℝ, ψ v) = 1 ∧ ∀ s : ℝ, ψ s ≠ 0 → |s| < ε := by
  let f : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨f.normed volume, ⟨f.contDiff_normed (n := ⊤), f.hasCompactSupport_normed⟩,
    f.nonneg_normed, f.integral_normed, fun (s : ℝ) (hs : f.normed volume s ≠ 0) => ?_⟩
  have h : s ∈ Function.support (f.normed volume) := hs
  rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  exact h

/-- The constraint test `∫ h(t) ψ_n(t - v) dt`, with `h` the step function `stepFn s₀ s₁ N σ` and
`ψ_n(s) = 2^n ψ(2^n s)`. -/
def cTest (ψ : ℝ → ℝ) (s₀ s₁ : ℝ) (n N : ℕ) (σ : Finset ℕ) (v : ℝ) : ℝ :=
  ∫ t : ℝ, stepFn s₀ s₁ N σ t * ((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))

theorem isTest_cTest {ψ : ℝ → ℝ} (hψ : IsTest ψ) (s₀ s₁ : ℝ) (n N : ℕ) (σ : Finset ℕ) :
    IsTest (cTest ψ s₀ s₁ n N σ) := by
  have hψn := isTest_dilate hψ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))
  exact (pairingIntegralSwap (fun _ : ℂ => (0 : ℂ)) (Split.admissible_const 0) _
    (stepFn s₀ s₁ N σ) hψn (measurable_stepFn s₀ s₁ N σ) ⟨1, abs_stepFn_le s₀ s₁ N σ⟩
    (hasCompactSupport_stepFn s₀ s₁ N σ)).1

theorem abs_cTest_le {ψ : ℝ → ℝ} (hψ : IsTest ψ) (hψ0 : ∀ v : ℝ, 0 ≤ ψ v)
    (hψ1 : (∫ v : ℝ, ψ v) = 1) (s₀ s₁ : ℝ) (n N : ℕ) (σ : Finset ℕ) (v : ℝ) :
    |cTest ψ s₀ s₁ n N σ v| ≤ 1 := by
  have hψn := isTest_dilate hψ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))
  have hint : Integrable (fun t : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v))) volume :=
    (hψn.1.continuous.integrable_of_hasCompactSupport hψn.2).comp_sub_right v
  have hone : ∫ t : ℝ, (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)) = 1 := by
    have e1 := integral_sub_right_eq_self (μ := volume)
      (fun s : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * s)) v
    rw [e1, integral_const_mul, Measure.integral_comp_mul_left (fun s : ℝ => ψ s), hψ1]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [abs_of_pos (inv_pos.2 h2), smul_eq_mul, mul_one, mul_inv_cancel₀ h2.ne']
  unfold cTest
  rw [← Real.norm_eq_abs, ← hone]
  refine norm_integral_le_of_norm_le hint (ae_of_all _ fun t : ℝ => ?_)
  have hp : 0 ≤ (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)) :=
    mul_nonneg (by positivity) (hψ0 _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_left hp (abs_stepFn_le s₀ s₁ N σ t)

theorem tsupport_cTest_subset {ψ : ℝ → ℝ} {ε : ℝ} (hψε : ∀ s : ℝ, ψ s ≠ 0 → |s| < ε)
    (s₀ s₁ : ℝ) (n N : ℕ) (σ : Finset ℕ) :
    tsupport (cTest ψ s₀ s₁ n N σ) ⊆ Icc (s₀ - ε) (s₁ + ε) := by
  refine closure_minimal (fun (v : ℝ) (hv : cTest ψ s₀ s₁ n N σ v ≠ 0) => ?_) isClosed_Icc
  by_contra hvn
  apply hv
  have h0 : ∀ t : ℝ, stepFn s₀ s₁ N σ t * ((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v))) = 0 := by
    intro (t : ℝ)
    by_cases ht : t ∈ Ico s₀ s₁
    · have hψz : ψ ((2 : ℝ) ^ n * (t - v)) = 0 := by
        by_contra hne
        have h1 := hψε _ hne
        have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have h3 : |t - v| < ε := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h1
          nlinarith [abs_nonneg (t - v)]
        rw [abs_lt] at h3
        exact hvn ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hψz, mul_zero, mul_zero]
    · rw [stepFn_eq_zero s₀ s₁ N σ ht, zero_mul]
  unfold cTest
  simp_rw [h0]
  exact integral_zero ℝ ℝ

/-! ### Constraints as linear maps, and their measurability -/

/-- `c ↦ ⟨Y_c, φ⟩` as a linear map on the coefficient space. -/
def dirPairLin {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (θ : (j : Fin m) → Fin (r j) → ℝ) (F : Fin m → ℂ → ℂ) (φ : ℝ → ℝ) :
    coeffSpace isReal r →ₗ[ℝ] ℝ where
  toFun (v : coeffSpace isReal r) := dirPair r θ F (v : (j : Fin m) → Fin (r j) → ℂ) φ
  map_add' (v w : coeffSpace isReal r) := by
    unfold dirPair
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun (j : Fin m) _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun (l : Fin (r j)) _ => ?_
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, Complex.add_re]
  map_smul' (t : ℝ) (v : coeffSpace isReal r) := by
    unfold dirPair
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun (j : Fin m) _ => Finset.sum_congr rfl
      fun (l : Fin (r j)) _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, Complex.real_smul, mul_assoc,
      Complex.re_ofReal_mul]

/-- `c ↦ ⟨Y_c, φ⟩` as a continuous linear map on the (finite-dimensional) coefficient space. -/
def dirPairCLM {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (θ : (j : Fin m) → Fin (r j) → ℝ) (F : Fin m → ℂ → ℂ) (φ : ℝ → ℝ) :
    coeffSpace isReal r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dirPairLin isReal r θ F φ)

theorem dirPairCLM_apply {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (θ : (j : Fin m) → Fin (r j) → ℝ) (F : Fin m → ℂ → ℂ) (φ : ℝ → ℝ)
    (v : coeffSpace isReal r) :
    dirPairCLM isReal r θ F φ v = dirPair r θ F (v : (j : Fin m) → Fin (r j) → ℂ) φ := rfl

/-- Pairings of jointly measurable random functions are measurable. -/
theorem measurable_lapPair {Ω : Type} (mΩ : MeasurableSpace Ω) (G : Ω → ℂ → ℂ)
    (hG : Measurable[mΩ.prod (borel ℂ)] (fun p : Ω × ℂ => G p.1 p.2)) {φ : ℝ → ℝ}
    (hφ : IsTest φ) : Measurable[mΩ] (fun x : Ω => lapPair (G x) 1 φ) := by
  let _ : MeasurableSpace Ω := mΩ
  have hline : Measurable (fun p : Ω × ℝ => (p.1, ((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
    measurable_fst.prodMk ((measurable_const.add
      ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const)))
  have hG' : Measurable (fun p : Ω × ℝ => G p.1 (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
    hG.comp hline
  have hL : Measurable (fun p : Ω × ℝ => testLaplace φ (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
    (testLaplaceEntire φ hφ).continuous.measurable.comp
      (measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const))
  have hint : Measurable (fun p : Ω × ℝ => G p.1 (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) *
      testLaplace φ (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) := hG'.mul hL
  unfold lapPair
  exact (hint.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _

/-- `x ↦ ⟨Y_c(x), φ⟩` is measurable for jointly measurable random functions `F`. -/
theorem measurable_dirPair {Ω : Type} (mΩ : MeasurableSpace Ω) {m : ℕ} (r : Fin m → ℕ)
    (θ : (j : Fin m) → Fin (r j) → ℝ) (F : Ω → Fin m → ℂ → ℂ)
    (hF : ∀ j : Fin m, Measurable[mΩ.prod (borel ℂ)] (fun p : Ω × ℂ => F p.1 j p.2))
    (c : (j : Fin m) → Fin (r j) → ℂ) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    Measurable[mΩ] (fun x : Ω => dirPair r θ (F x) c φ) := by
  let _ : MeasurableSpace Ω := mΩ
  unfold dirPair
  refine Finset.measurable_sum _ fun (j : Fin m) _ => Finset.measurable_sum _
    fun (l : Fin (r j)) _ => ?_
  have hpow : Measurable (fun p : Ω × ℂ => p.2 ^ ((θ j l : ℝ) : ℂ)) :=
    measurable_snd.pow_const _
  have h := measurable_lapPair mΩ (fun (x : Ω) (z : ℂ) => z ^ ((θ j l : ℝ) : ℂ) * F x j z)
    (hpow.mul (hF j)) hφ
  exact Complex.measurable_re.comp (measurable_const.mul h)

/-! ### Wiring -/

/-- Elimination with the
inclusion in the events required only almost surely. -/
theorem kill_of_events_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (g : ℕ → Ω → V →L[ℝ] ℝ) (c : ℕ → ℝ) (hc : ∀ k : ℕ, 0 ≤ c k) (P : Ω → V)
    (E : ℝ → Set Ω) (hE : ∀ M : ℝ, μ (E M) = 0)
    (hsub : ∀ᵐ ω ∂μ, ∀ M : ℝ, (∀ k : ℕ, |g k ω (P ω)| ≤ M * c k) → ω ∈ E M) :
    ∀ᵐ ω ∂μ, P ω ∉ survive (fun k : ℕ => g k ω) c := by
  have hnull : ∀ᵐ ω ∂μ, ∀ M : ℕ, ω ∉ E (M : ℝ) :=
    ae_all_iff.2 fun M : ℕ => measure_eq_zero_iff_ae_notMem.1 (hE M)
  filter_upwards [hsub, hnull] with (ω : Ω) h1 h2
  intro (hmem : P ω ∈ survive (fun k : ℕ => g k ω) c)
  obtain ⟨M, hM⟩ := mem_survive.1 hmem
  exact h2 ⌈M⌉₊ (h1 _ fun k : ℕ =>
    (hM k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil M) (hc k)))

/-- Admissibility of `z^θ e^{a}(1 + q)` from that of its two parts. -/
theorem admissible_split {θ : ℝ} {a q : ℂ → ℂ}
    (h1 : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)))
    (h2 : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z)) :
    LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a z) * (1 + q z))) := by
  have h := Split.admissible_add h1 h2
  have e : (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a z) * (1 + q z))) =
      fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) + z ^ (θ : ℂ) * Complex.exp (a z) * q z := by
    funext (z : ℂ)
    ring
  rw [e]
  exact h

/-- From the truncated coordinates back to the given ones: equal versions of the noise on
`(0, b)` on `Re z > 0`, and equal pairings of the `Q`-parts. -/
theorem lapPair_trunc_eq {θ : ℝ} {a a' q q' : ℂ → ℂ} (haa : ∀ z : ℂ, 0 < z.re → a z = a' z)
    (h1 : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)))
    (h2 : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z))
    (h3 : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q' z))
    {φ : ℝ → ℝ} (hφ : IsTest φ)
    (htr : lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z) 1 φ =
      lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q' z) 1 φ) :
    lapPair (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a' z) * (1 + q' z))) 1 φ =
      lapPair (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a z) * (1 + q z))) 1 φ := by
  have hsplit : ∀ qq : ℂ → ℂ,
      (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a z) * (1 + qq z))) =
      fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) + z ^ (θ : ℂ) * Complex.exp (a z) * qq z := by
    intro (qq : ℂ → ℂ)
    funext (z : ℂ)
    ring
  calc lapPair (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a' z) * (1 + q' z))) 1 φ
      = lapPair (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a z) * (1 + q' z))) 1 φ := by
        refine Split.lapPair_congr_line 1 φ fun t : ℝ => ?_
        have hz : 0 < (((1 : ℝ) : ℂ) + (t : ℂ) * I).re := by simp
        rw [haa _ hz]
    _ = lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)) 1 φ +
          lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q' z) 1 φ := by
        rw [hsplit q']
        exact Split.lapPair_add h1 h3 hφ
    _ = lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)) 1 φ +
          lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z) 1 φ := by
        rw [htr]
    _ = lapPair (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (a z) * (1 + q z))) 1 φ := by
        rw [hsplit q]
        exact (Split.lapPair_add h1 h2 hφ).symm

/-- The intervals of M5: `l_h = β - (β - α) 2^{-h}`, increasing from `α` to `β`. -/
theorem exists_intervals {α β : ℝ} (hαβ : α < β) : ∃ lh : ℕ → ℝ, Monotone lh ∧
    (∀ h : ℕ, α ≤ lh h) ∧ (∀ h : ℕ, lh h ≤ β) ∧ ∀ h : ℕ, lh h < lh (h + 1) := by
  have hd : 0 < β - α := sub_pos.2 hαβ
  have hlt : ∀ h : ℕ, β - (β - α) / 2 ^ h < β - (β - α) / 2 ^ (h + 1) := by
    intro (h : ℕ)
    have : (β - α) / 2 ^ (h + 1) < (β - α) / 2 ^ h := by
      rw [pow_succ]
      have h2 : (0 : ℝ) < 2 ^ h := by positivity
      rw [div_lt_div_iff₀ (by positivity) h2]
      nlinarith
    linarith
  refine ⟨fun h : ℕ => β - (β - α) / 2 ^ h, monotone_nat_of_le_succ fun h : ℕ => (hlt h).le,
    fun h : ℕ => ?_, fun h : ℕ => ?_, hlt⟩
  · have : (β - α) / 2 ^ h ≤ β - α := div_le_self hd.le (one_le_pow₀ (by norm_num))
    linarith
  · have : 0 ≤ (β - α) / 2 ^ h := by positivity
    linarith

end NewCoordOsc

open NewCoordOsc

/-- **Round 4b, block G1.** `NewCoordOsc` from `Lemma_6_3`: the elimination of directions in the
coordinates of (6.1), for one `b > 0` and one interval `[α, β]`. -/
theorem newCoordOsc (h63 : Lemma_6_3) : NewCoordOsc := by
  intro (Ω : Type) _ (μ : Measure Ω) (hμ : IsProbabilityMeasure μ) (m : ℕ)
    (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (hW : IsWhiteNoise μ (2 * m) W)
    (isReal : Fin m → Prop) (r : Fin m → ℕ) (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    (hr : ∀ j : Fin m, 0 < r j) (hmono : ∀ j : Fin m, StrictMono (qs j))
    (hθ : ∀ j : Fin m, -(1 / 2 : ℝ) ≤ (qs j ⟨0, hr j⟩ : ℝ) - κ j / 2)
    (b : ℝ) (α : ℝ) (β : ℝ) (hb : 0 < b) (hbα : b < α) (hαβ : α < β) (_hβ : β < 2 * b)
    (A : Fin m → ℂ → Ω → ℂ) (Q : Fin m → ℂ → Ω → ℂ)
    (hAm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => A j p.2 p.1))
    (hQm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1))
    (hAd : ∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => A j z x) {z : ℂ | 0 < z.re})
    (hQd : ∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Q j z x) {z : ℂ | 0 < z.re})
    (hAv : ∀ (j : Fin m) (z : ℂ), 0 < z.re →
      A j z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z))
    (hQv : ∀ (j : Fin m) (z : ℂ), 0 < z.re →
      Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioi b) z))
  -- the intervals `J_h = [s₀ h, s₁ h] ⊂ (l_h, l_{h+1})` and the room `ε h` around them
  obtain ⟨lh, hlmono, hαl, hlβ, hllt⟩ := exists_intervals hαβ
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℕ → ℝ, s₀ = fun h : ℕ => lh h + (lh (h + 1) - lh h) / 4 :=
    ⟨_, rfl⟩
  obtain ⟨s₁, hs₁def⟩ : ∃ s₁ : ℕ → ℝ, s₁ = fun h : ℕ => lh h + 3 * (lh (h + 1) - lh h) / 4 :=
    ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun h : ℕ => (lh (h + 1) - lh h) / 8 := ⟨_, rfl⟩
  have hε : ∀ h : ℕ, 0 < ε h := fun h : ℕ => by
    rw [hεdef]
    have := hllt h
    dsimp only
    linarith
  have hls₀ : ∀ h : ℕ, lh h < s₀ h := fun h : ℕ => by
    rw [hs₀def]
    have := hllt h
    dsimp only
    linarith
  have hs₀₁ : ∀ h : ℕ, s₀ h < s₁ h := fun h : ℕ => by
    rw [hs₀def, hs₁def]
    have := hllt h
    dsimp only
    linarith
  have hs₁r : ∀ h : ℕ, s₁ h < lh (h + 1) := fun h : ℕ => by
    rw [hs₁def]
    have := hllt h
    dsimp only
    linarith
  have hlo : ∀ h : ℕ, α ≤ s₀ h - ε h := fun h : ℕ => by
    rw [hs₀def, hεdef]
    have := hllt h
    have := hαl h
    dsimp only
    linarith
  have hhi : ∀ h : ℕ, s₁ h + ε h < lh (h + 1) := fun h : ℕ => by
    rw [hs₁def, hεdef]
    have := hllt h
    dsimp only
    linarith
  have hbl : ∀ h : ℕ, b ≤ lh h := fun h : ℕ => (hbα.trans_le (hαl h)).le
  have hbr : ∀ h : ℕ, b < lh (h + 1) := fun h : ℕ => hbα.trans_le (hαl (h + 1))
  have hJα : ∀ h : ℕ, Icc (s₀ h - ε h) (s₁ h + ε h) ⊆ Icc α β := fun h : ℕ =>
    Icc_subset_Icc (hlo h) ((hhi h).le.trans (hlβ (h + 1)))
  have hJr : ∀ h : ℕ, Icc (s₀ h - ε h) (s₁ h + ε h) ⊆ Iio (lh (h + 1)) :=
    fun (h : ℕ) (v : ℝ) (hv : v ∈ Icc (s₀ h - ε h) (s₁ h + ε h)) => lt_of_le_of_lt hv.2 (hhi h)
  -- the mollifiers, one for each step (M5)
  choose ψh hψt hψ0 hψ1 hψε using fun h : ℕ => exists_mollifier (hε h)
  -- versions of the noise on `(0, b)` and of `Q` truncated at `l_{h+1}`, measurable for
  -- `noiseSigma`
  have hND := noiseKernelDominated
  choose A' hA'm hA'd hA'v using fun j : Fin m =>
    noiseGVersionOn Ω μ hμ m W hW isReal j noiseKernel (Ioo 0 b) measurableSet_Ioo
      (fun (z : ℂ) (_ : 0 < z.re) => hND.1 z)
      (fun (u : ℝ) (_ : 0 < u) => (hND.2.1 u).differentiableOn) hND.2.2
  obtain ⟨hQK1, hQK2, hQK3⟩ := qKernelDominated b hb
  have hQ'ex : ∀ (h : ℕ) (j : Fin m), ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod (noiseSigma W (Ioo b (lh (h + 1)))) (borel ℂ)]
        (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioo b (lh (h + 1))) z) := by
    intro (h : ℕ) (j : Fin m)
    obtain ⟨G, h1, h2, h3⟩ := noiseGVersionOn Ω μ hμ m W hW isReal j (qKernelOn (Ioi b))
      (Ioo b (lh (h + 1))) measurableSet_Ioo (fun (z : ℂ) (_ : 0 < z.re) => hQK1 z)
      (fun (u : ℝ) (hu : 0 < u) => (hQK2 u hu).differentiableOn) hQK3
    refine ⟨G, h1, h2, fun (z : ℂ) (hz : 0 < z.re) => ?_⟩
    have e : (Ioo b (lh (h + 1))).indicator (qKernelOn (Ioi b) z) =
        qKernelOn (Ioo b (lh (h + 1))) z := by
      funext (u : ℝ)
      by_cases hu : u ∈ Ioo b (lh (h + 1))
      · simp only [qKernelOn, indicator_of_mem hu, indicator_of_mem (Ioo_subset_Ioi_self hu)]
      · simp only [qKernelOn, indicator_of_notMem hu]
    rw [← e]
    exact h3 z hz
  choose Q' hQ'm hQ'd hQ'v using hQ'ex
  have hA'm' : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => A' j p.2 p.1) := fun j : Fin m =>
    (hA'm j).mono (MeasurableSpace.prod_mono (NoiseRestrict.noiseSigma_le hW _) le_rfl) le_rfl
  have hQ'm' : ∀ (h : ℕ) (j : Fin m), Measurable (fun p : Ω × ℂ => Q' h j p.2 p.1) :=
    fun (h : ℕ) (j : Fin m) =>
      (hQ'm h j).mono (MeasurableSpace.prod_mono (NoiseRestrict.noiseSigma_le hW _) le_rfl) le_rfl
  -- the filtration
  obtain ⟨𝓕, h𝓕def⟩ : ∃ 𝓕 : ℕ → MeasurableSpace Ω,
      𝓕 = fun h : ℕ => noiseSigma W (Ioc 0 (lh h)) := ⟨_, rfl⟩
  have h𝓕 : Monotone 𝓕 := by
    intro (h : ℕ) (h' : ℕ) (hh : h ≤ h')
    rw [h𝓕def]
    exact NoiseRestrict.noiseSigma_mono W (Ioc_subset_Ioc_right (hlmono hh))
  -- the constraints
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × Finset ℕ)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℕ → ℝ → ℝ,
      φ = fun (h k : ℕ) => cTest (ψh h) (s₀ h) (s₁ h) (e k).1 (e k).2.1 (e k).2.2 := ⟨_, rfl⟩
  have hφt : ∀ h k : ℕ, IsTest (φ h k) := fun h k : ℕ => by
    rw [hφdef]
    exact isTest_cTest (hψt h) _ _ _ _ _
  have hφs : ∀ h k : ℕ, tsupport (φ h k) ⊆ Icc (s₀ h - ε h) (s₁ h + ε h) := fun h k : ℕ => by
    rw [hφdef]
    exact tsupport_cTest_subset (hψε h) _ _ _ _ _
  have hφb : ∀ (h k : ℕ) (v : ℝ), |φ h k v| ≤ 1 := fun (h k : ℕ) (v : ℝ) => by
    rw [hφdef]
    exact abs_cTest_le (hψt h) (hψ0 h) (hψ1 h) _ _ _ _ _ v
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℕ → Ω → coeffSpace isReal r →L[ℝ] ℝ,
      f = fun (h k : ℕ) (x : Ω) => dirPairCLM isReal r (dirExp qs κ)
        (fun (j : Fin m) (z : ℂ) => Complex.exp (A' j z x) * (1 + Q' h j z x)) (φ h k) :=
    ⟨_, rfl⟩
  have hfapp : ∀ (h k : ℕ) (x : Ω) (v : coeffSpace isReal r), f h k x v =
      dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (A' j z x) * (1 + Q' h j z x))
        (v : (j : Fin m) → Fin (r j) → ℂ) (φ h k) := by
    intro (h : ℕ) (k : ℕ) (x : Ω) (v : coeffSpace isReal r)
    rw [hfdef]
    rfl
  -- strict measurability of the truncated constraints
  have hf : ∀ (h k : ℕ) (v : coeffSpace isReal r),
      Measurable[𝓕 (h + 1)] fun x : Ω => f h k x v := by
    intro (h : ℕ) (k : ℕ) (v : coeffSpace isReal r)
    simp_rw [hfapp]
    have hle1 : noiseSigma W (Ioo 0 b) ≤ 𝓕 (h + 1) := by
      rw [h𝓕def]
      exact NoiseRestrict.noiseSigma_mono W fun (u : ℝ) (hu : u ∈ Ioo 0 b) =>
        ⟨hu.1, (hu.2.trans_le (hbl (h + 1))).le⟩
    have hle2 : noiseSigma W (Ioo b (lh (h + 1))) ≤ 𝓕 (h + 1) := by
      rw [h𝓕def]
      exact NoiseRestrict.noiseSigma_mono W fun (u : ℝ) (hu : u ∈ Ioo b (lh (h + 1))) =>
        ⟨hb.trans hu.1, hu.2.le⟩
    have hF : ∀ j : Fin m, Measurable[MeasurableSpace.prod (𝓕 (h + 1)) (borel ℂ)]
        (fun p : Ω × ℂ => Complex.exp (A' j p.2 p.1) * (1 + Q' h j p.2 p.1)) := by
      intro (j : Fin m)
      have h1 : Measurable[MeasurableSpace.prod (𝓕 (h + 1)) (borel ℂ)]
          (fun p : Ω × ℂ => A' j p.2 p.1) :=
        (hA'm j).mono (MeasurableSpace.prod_mono hle1 le_rfl) le_rfl
      have h2 : Measurable[MeasurableSpace.prod (𝓕 (h + 1)) (borel ℂ)]
          (fun p : Ω × ℂ => Q' h j p.2 p.1) :=
        (hQ'm h j).mono (MeasurableSpace.prod_mono hle2 le_rfl) le_rfl
      exact (Complex.measurable_exp.comp h1).mul (measurable_const.add h2)
    exact measurable_dirPair (𝓕 (h + 1)) r (dirExp qs κ)
      (fun (x : Ω) (j : Fin m) (z : ℂ) => Complex.exp (A' j z x) * (1 + Q' h j z x)) hF
      (v : (j : Fin m) → Fin (r j) → ℂ) (hφt h k)
  -- `hkill`, from `Lemma_6_3`
  have hkill : ∀ h : ℕ, ∀ P : Ω → coeffSpace isReal r, Measurable[𝓕 h] P →
      (∀ ω : Ω, P ω ≠ 0) →
      ∀ᵐ ω ∂μ, P ω ∉ survive (fun k : ℕ => f h k ω) ((fun _ _ : ℕ => (1 : ℝ)) h) := by
    intro (h : ℕ) (P : Ω → coeffSpace isReal r) (hPm : Measurable[𝓕 h] P)
      (hP0 : ∀ ω : Ω, P ω ≠ 0)
    have hP'm : Measurable[noiseSigma W (Ioc 0 (lh h))]
        (fun x : Ω => (P x : (j : Fin m) → Fin (r j) → ℂ)) := by
      have hPm' : Measurable[noiseSigma W (Ioc 0 (lh h))] P := by
        rw [h𝓕def] at hPm
        exact hPm
      exact @Measurable.comp Ω (coeffSpace isReal r) ((j : Fin m) → Fin (r j) → ℂ)
        (noiseSigma W (Ioc 0 (lh h))) _ _ _ P measurable_subtype_coe hPm'
    have hP'mem : ∀ x : Ω, (P x : (j : Fin m) → Fin (r j) → ℂ) ∈ coeffSpace isReal r :=
      fun x : Ω => (P x).2
    have hP'0 : ∀ x : Ω, (P x : (j : Fin m) → Fin (r j) → ℂ) ≠ 0 :=
      fun (x : Ω) (hx : (P x : (j : Fin m) → Fin (r j) → ℂ) = 0) => hP0 x (Subtype.ext hx)
    have hadm : ∀ᵐ x ∂μ, ∀ (j : Fin m) (l : Fin (r j)), LaplaceAdmissible (fun z : ℂ =>
        z ^ ((dirExp qs κ j l : ℝ) : ℂ) * (Complex.exp (A' j z x) * (1 + Q' h j z x))) := by
      have hTA := ae_all_iff.2 fun j : Fin m =>
        truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioo b (lh (h + 1))) hb measurableSet_Ioo
          Ioo_subset_Ioi_self (A' j) (Q' h j) (hA'm' j) (hQ'm' h j) (hA'd j) (hQ'd h j)
          (hA'v j) (hQ'v h j)
      filter_upwards [hTA] with (x : Ω) hx
      intro (j : Fin m) (l : Fin (r j))
      exact admissible_split (hx j (dirExp qs κ j l)).1 (hx j (dirExp qs κ j l)).2
    refine kill_of_events_ae μ (f h) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => zero_le_one) P
      (fun M : ℝ => {x : Ω | ∀ n : ℕ, ∫⁻ t in Icc (s₀ h) (s₁ h),
        (‖dirPair r (dirExp qs κ)
          (fun (j : Fin m) (z : ℂ) => Complex.exp (A' j z x) * (1 + Q' h j z x))
          (P x : (j : Fin m) → Fin (r j) → ℂ)
          (fun v : ℝ => (2 : ℝ) ^ n * ψh h ((2 : ℝ) ^ n * (t - v)))‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal M})
      (fun M : ℝ => h63 Ω μ hμ m W hW isReal r qs κ hr hmono hθ b (lh h) (s₀ h) (s₁ h)
        (lh (h + 1)) hb (hbl h) (hls₀ h) (hs₀₁ h) (hs₁r h) A' (Q' h) hA'm' (hQ'm' h) hA'd
        (hQ'd h) hA'v (hQ'v h) (ψh h) (hψt h) (hψ0 h) (hψ1 h)
        (fun x : Ω => (P x : (j : Fin m) → Fin (r j) → ℂ)) hP'm hP'mem hP'0 M) ?_
    filter_upwards [hadm] with (x : Ω) hx
    intro (M : ℝ) (hM : ∀ k : ℕ, |f h k x (P x)| ≤ M * 1) (n : ℕ)
    refine lintegral_le_of_constraints r (dirExp qs κ)
      (fun (j : Fin m) (z : ℂ) => Complex.exp (A' j z x) * (1 + Q' h j z x)) hx
      (P x : (j : Fin m) → Fin (r j) → ℂ) (hψt h) (hs₀₁ h) n
      fun (N : ℕ) (σ : Finset ℕ) => ?_
    obtain ⟨k, hk⟩ := he (n, N, σ)
    have hb1 := hM k
    rw [mul_one, hfapp, hφdef] at hb1
    simp only [hk] at hb1
    exact hb1
  -- the elimination
  have hElim := ae_iInf_survive_eq_bot (μ := μ) 𝓕 h𝓕 f (fun _ _ : ℕ => (1 : ℝ))
    (fun _ _ : ℕ => zero_le_one) hf hkill
  -- back to the given versions
  have hAA' : ∀ᵐ x ∂μ, ∀ (j : Fin m) (z : ℂ), 0 < z.re → A j z x = A' j z x := by
    refine ae_all_iff.2 fun j : Fin m => ?_
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hVU := versionUnique Ω μ {z : ℂ | 0 < z.re} hU (A j) (A' j)
      ((hAd j).mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => A j z x)
        {z : ℂ | 0 < z.re}) => hx.continuousOn)
      ((hA'd j).mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => A' j z x)
        {z : ℂ | 0 < z.re}) => hx.continuousOn)
      fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => (hAv j z hz).trans (hA'v j z hz).symm
    filter_upwards [hVU] with (x : Ω) hx
    exact fun (z : ℂ) (hz : 0 < z.re) => hx z hz
  have htr : ∀ᵐ x ∂μ, ∀ (h : ℕ) (j : Fin m) (θ : ℝ) (ϕ : ℝ → ℝ), IsTest ϕ →
      tsupport ϕ ⊆ Iio (lh (h + 1)) →
      lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x) * Q j z x) 1 ϕ =
        lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x) * Q' h j z x) 1 ϕ :=
    ae_all_iff.2 fun h : ℕ => ae_all_iff.2 fun j : Fin m =>
      truncationNoContribution_holds Ω μ hμ m W hW isReal j b (lh (h + 1)) hb (hbr h) (A j) (Q j)
        (Q' h j) (hAm j) (hQm j) (hQ'm' h j) (hAd j) (hQd j) (hQ'd h j) (hAv j) (hQv j)
        (hQ'v h j)
  have hadmA : ∀ᵐ x ∂μ, ∀ (j : Fin m) (θ : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x)) ∧
      LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x) * Q j z x) :=
    ae_all_iff.2 fun j : Fin m =>
      truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioi b) hb measurableSet_Ioi subset_rfl (A j)
        (Q j) (hAm j) (hQm j) (hAd j) (hQd j) (hAv j) (hQv j)
  have hadmQ' : ∀ᵐ x ∂μ, ∀ (h : ℕ) (j : Fin m) (θ : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x) * Q' h j z x) :=
    ae_all_iff.2 fun h : ℕ => ae_all_iff.2 fun j : Fin m => by
      filter_upwards [truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioo b (lh (h + 1))) hb
        measurableSet_Ioo Ioo_subset_Ioi_self (A j) (Q' h j) (hAm j) (hQ'm' h j) (hAd j)
        (hQ'd h j) (hAv j) (hQ'v h j)] with (x : Ω) hx
      exact fun θ : ℝ => (hx θ).2
  filter_upwards [hElim, hAA', htr, hadmA, hadmQ'] with (x : Ω) hx1 hx2 hx3 hx4 hx5
  intro (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r) (hc0 : c ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ ϕ : ℝ → ℝ, IsTest ϕ → tsupport ϕ ⊆ Icc α β → ∀ K : ℝ,
      (∀ v : ℝ, |ϕ v| ≤ K) →
      |dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (A j z x) * (1 + Q j z x))
        c ϕ| ≤ M * K)
  obtain ⟨M, hM⟩ := hbdd
  have hmem : (⟨c, hc⟩ : coeffSpace isReal r) ∈
      ⨅ h ∈ Finset.range (Module.finrank ℝ (coeffSpace isReal r)),
        survive (fun k : ℕ => f h k x) ((fun _ _ : ℕ => (1 : ℝ)) h) := by
    simp only [Submodule.mem_iInf]
    intro (h : ℕ) _
    refine ⟨M, fun k : ℕ => ?_⟩
    have heq : f h k x ⟨c, hc⟩ = dirPair r (dirExp qs κ)
        (fun (j : Fin m) (z : ℂ) => Complex.exp (A j z x) * (1 + Q j z x)) c (φ h k) := by
      rw [hfapp]
      unfold dirPair
      refine Finset.sum_congr rfl fun (j : Fin m) _ => Finset.sum_congr rfl
        fun (l : Fin (r j)) _ => ?_
      have hpair : lapPair (fun z : ℂ => z ^ ((dirExp qs κ j l : ℝ) : ℂ) *
            (Complex.exp (A' j z x) * (1 + Q' h j z x))) 1 (φ h k) =
          lapPair (fun z : ℂ => z ^ ((dirExp qs κ j l : ℝ) : ℂ) *
            (Complex.exp (A j z x) * (1 + Q j z x))) 1 (φ h k) :=
        lapPair_trunc_eq (a := fun z : ℂ => A j z x) (a' := fun z : ℂ => A' j z x)
          (q := fun z : ℂ => Q j z x) (q' := fun z : ℂ => Q' h j z x)
          (fun (z : ℂ) (hz : 0 < z.re) => hx2 j z hz) (hx4 j _).1 (hx4 j _).2 (hx5 h j _)
          (hφt h k) (hx3 h j _ (φ h k) (hφt h k) ((hφs h k).trans (hJr h)))
      rw [hpair]
    rw [heq]
    exact hM (φ h k) (hφt h k) ((hφs h k).trans (hJα h)) 1 (hφb h k)
  rw [hx1] at hmem
  exact hc0 (congrArg Subtype.val ((Submodule.mem_bot ℝ).1 hmem))


end

end LocalSigns
