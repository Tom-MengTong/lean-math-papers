import LocalSigns.Interfaces4b

set_option autoImplicit false

/-!
# Round 4b, block E: Lemma 6.2 and `MollifiedL2Rep`

* `mollifiedL2Rep : MollifiedL2Rep`. For a test `φ` supported in `(-δ, δ)`,
  `∫ φ (u * ψ_n) = ⟨u, T_n⟩` with `T_n(v) = ∫ φ(t) ψ_n(t - v) dt` (`pairingIntegralSwap`).
  `T_n` is `φ` mollified by the reflection `s ↦ ψ(-s)` at scale `2^{-n}`, so
  `⟨u, T_n⟩ → ⟨u, φ⟩` (`mollifierPairing`). The mollified functions are continuous
  (`Lemma62.continuous_lapPair_translate`, dominated convergence on the line `Re z = 1`), so
  Cauchy–Schwarz on `(-δ, δ)` (`Lemma62.norm_integral_mul_le`) bounds `|⟨u, T_n⟩|` by
  `√K ‖φ‖₂` along the subsequence.
* `lemma_6_2 : Lemma_6_2`. Let `T_b = {√n 𝓡_{j,b}(n) → 0 along the integers}`, with
  `𝓡_{j,b} = z^θ e^{A}`.
  - *Reduction to `P = 1`.* Off the null set where `z^θ e^{A}` fails to be admissible
    (`Split.ae_admissible_exp_A`), `l2RepPoly` and `valueFromL2Rep` put every sample with an
    `L²` representative of `P(∂) w_{j,b}` near `0` in `T_b`.
  - *Zero-one law.* For `0 < h < b` let `G` be a version on `(0, h)` (`noiseGVersionOn`),
    measurable for `noiseSigma W (Ioo 0 h)`. At the integers, almost surely
    `A(n) = G(n) + Q(n) - Q(1)` with `Q` the noise integral of `qKernelOn (Ioo h b)`
    (`NoiseRestrict.noiseGval_add_sub`, countably many points), and `Q(n) → 0` (`qDecay`), so
    `T_b` agrees almost surely with the event for `G`. `tailZeroOne` (with `b/2`) gives
    `μ T_b ∈ {0, 1}`.
  - *`μ T_b ≠ 1`.* `Re A(n)` is a centered Gaussian (`Lemma52.hasLaw_re_noiseGval`), so
    `P(Re A(n) ≥ 0) ≥ 1/2` (`Lemma62.half_le_gaussianReal_Ici`, any variance), and then
    `|√n 𝓡_{j,b}(n)| ≥ 1` (`Lemma62.one_le_norm_seq`, `θ ≥ -1/2`). Almost sure convergence
    would give convergence in probability (`tendstoInMeasure_of_tendsto_ae`), a contradiction.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace Lemma62

/-! ## `MollifiedL2Rep` -/

/-- The pairing against the translates `ψ(t - ·)` is continuous in `t`: on the line
`Re z = 1` its integrand is `F(z) e^{tz} Λ_{ψ(-·)}(z)`, dominated locally uniformly in `t`. -/
lemma continuous_lapPair_translate {F : ℂ → ℂ} (hF : LaplaceAdmissible F) {ψ : ℝ → ℝ}
    (hψ : IsTest ψ) : Continuous (fun t : ℝ => lapPair F 1 (fun v : ℝ => ψ (t - v))) := by
  have hψr : IsTest (fun w : ℝ => ψ (-w)) := by
    have := (testClosure ψ hψ).2.2.1 0
    simpa using this
  have hΛt : ∀ (t : ℝ) (z : ℂ), testLaplace (fun v : ℝ => ψ (t - v)) z =
      Complex.exp ((t : ℂ) * z) * testLaplace (fun w : ℝ => ψ (-w)) z := by
    intro (t : ℝ) (z : ℂ)
    have h := LaplaceFunction.testLaplace_translate (fun w : ℝ => ψ (-w)) (-t) z
    have e : (fun v : ℝ => ψ (t - v)) = fun v : ℝ => ψ (-(v + -t)) := by
      ext (v : ℝ)
      congr 1
      ring
    rw [e]
    refine h.trans ?_
    congr 2
    push_cast
    ring
  have hFc : Continuous (fun s : ℝ => F (((1 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    hF.1.continuousOn.comp_continuous (by fun_prop) (fun (s : ℝ) => by simp)
  have hΛc : Continuous (fun s : ℝ =>
      testLaplace (fun w : ℝ => ψ (-w)) (((1 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    (testLaplaceEntire _ hψr).continuous.comp (by fun_prop)
  have hint := lapPairIntegrable F hF _ hψr 1 one_pos
  have e : (fun t : ℝ => lapPair F 1 (fun v : ℝ => ψ (t - v))) = fun t : ℝ =>
      (1 / (2 * π) : ℂ) * ∫ s : ℝ, F (((1 : ℝ) : ℂ) + (s : ℂ) * I) *
        (Complex.exp ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)) *
          testLaplace (fun w : ℝ => ψ (-w)) (((1 : ℝ) : ℂ) + (s : ℂ) * I)) := by
    funext (t : ℝ)
    unfold lapPair
    simp_rw [hΛt t]
  rw [e]
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun t₀ : ℝ => ?_)
  refine (continuousOn_of_dominated (s := Ioo (t₀ - 1) (t₀ + 1))
    (bound := fun s : ℝ => Real.exp (t₀ + 1) *
      ‖F (((1 : ℝ) : ℂ) + (s : ℂ) * I) *
        testLaplace (fun w : ℝ => ψ (-w)) (((1 : ℝ) : ℂ) + (s : ℂ) * I)‖)
    ?_ ?_ ?_ ?_).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  · intro (t : ℝ) _
    exact (hFc.mul ((by fun_prop : Continuous (fun s : ℝ =>
      Complex.exp ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)))).mul hΛc)).aestronglyMeasurable
  · intro (t : ℝ) (ht : t ∈ Ioo (t₀ - 1) (t₀ + 1))
    refine ae_of_all _ (fun s : ℝ => ?_)
    have hre : ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)).re = t := by simp
    rw [norm_mul, norm_mul, Complex.norm_exp, hre, norm_mul]
    have het : Real.exp t ≤ Real.exp (t₀ + 1) := Real.exp_le_exp.2 ht.2.le
    have key : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a * (Real.exp t * c) ≤ Real.exp (t₀ + 1) * (a * c) :=
      fun (a : ℝ) (c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) => by
        nlinarith [mul_nonneg (sub_nonneg.2 het) (mul_nonneg ha hc)]
    exact key _ _ (norm_nonneg _) (norm_nonneg _)
  · exact hint.norm.const_mul _
  · exact ae_of_all _ (fun s : ℝ => Continuous.continuousOn (by fun_prop))

/-- Cauchy–Schwarz on `(-δ, δ)`: for a test `φ` supported there and a continuous `g`,
`|∫ φ g| ≤ ‖φ‖₂ (∫_{-δ}^{δ} |g|²)^{1/2}`. -/
lemma norm_integral_mul_le {φ : ℝ → ℝ} (hφ : IsTest φ) {δ : ℝ} (hδ : 0 < δ)
    (hφs : tsupport φ ⊆ Ioo (-δ) δ) {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ t : ℝ, (φ t : ℂ) * g t‖ ≤
      Real.sqrt (∫ t : ℝ, φ t ^ (2 : ℕ)) * Real.sqrt (∫ v in (-δ)..δ, ‖g v‖ ^ (2 : ℕ)) := by
  have hzero : ∀ t : ℝ, t ∉ Ioc (-δ) δ → φ t = 0 := by
    intro (t : ℝ) (ht : t ∉ Ioc (-δ) δ)
    by_contra hne
    exact ht (Ioo_subset_Ioc_self (hφs (subset_tsupport φ hne)))
  have h1 : ‖∫ t : ℝ, (φ t : ℂ) * g t‖ ≤ ∫ t : ℝ, |φ t| * ‖g t‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext (t : ℝ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∫ t : ℝ, |φ t| * ‖g t‖ = ∫ t in Ioc (-δ) δ, |φ t| * ‖g t‖ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro (t : ℝ) (ht : t ∉ Ioc (-δ) δ)
    rw [hzero t ht, abs_zero, zero_mul]
  have h3 : ∫ t : ℝ, φ t ^ (2 : ℕ) = ∫ t in Ioc (-δ) δ, |φ t| ^ (2 : ℝ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      funext (t : ℝ)
      rw [Real.rpow_two, sq_abs]
    · intro (t : ℝ) (ht : t ∉ Ioc (-δ) δ)
      rw [hzero t ht]
      simp
  have h4 : ∫ v in (-δ)..δ, ‖g v‖ ^ (2 : ℕ) = ∫ t in Ioc (-δ) δ, ‖g t‖ ^ (2 : ℝ) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    congr 1
    funext (t : ℝ)
    rw [Real.rpow_two]
  obtain ⟨Cφ, hCφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
    hg.continuousOn
  have hm1 : MemLp (fun t : ℝ => |φ t|) (ENNReal.ofReal 2) (volume.restrict (Ioc (-δ) δ)) :=
    MemLp.of_bound (continuous_abs.comp hφ.1.continuous).aestronglyMeasurable Cφ
      (ae_of_all _ fun (t : ℝ) => by simpa using hCφ t)
  have hm2 : MemLp (fun t : ℝ => ‖g t‖) (ENNReal.ofReal 2) (volume.restrict (Ioc (-δ) δ)) :=
    MemLp.of_bound hg.norm.aestronglyMeasurable Cg
      (ae_restrict_of_forall_mem measurableSet_Ioc fun (t : ℝ) (ht : t ∈ Ioc (-δ) δ) => by
        simpa using hCg t (Ioc_subset_Icc_self ht))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun (t : ℝ) => abs_nonneg (φ t)) (ae_of_all _ fun (t : ℝ) => norm_nonneg (g t))
    hm1 hm2
  calc ‖∫ t : ℝ, (φ t : ℂ) * g t‖ ≤ ∫ t in Ioc (-δ) δ, |φ t| * ‖g t‖ := h1.trans_eq h2
    _ ≤ _ := hH
    _ = _ := by rw [h3, h4, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- The scaled mollifiers `ψ_n(w) = 2^n ψ(2^n w)` are tests. -/
lemma isTest_scale {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) :
    IsTest (fun w : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * w)) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨contDiff_const.mul (hψ.1.comp (contDiff_const.mul contDiff_id)), ?_⟩
  have h := hψ.2.comp_homeomorph (Homeomorph.mulLeft₀ ((2 : ℝ) ^ n) hpos.ne')
  have e : (fun w : ℝ => ψ ((2 : ℝ) ^ n * w)) =
      ψ ∘ (Homeomorph.mulLeft₀ ((2 : ℝ) ^ n) hpos.ne') := by
    ext (w : ℝ)
    simp
  have h' : HasCompactSupport (fun w : ℝ => ψ ((2 : ℝ) ^ n * w)) := by
    rw [e]
    exact h
  exact h'.mul_left

end Lemma62

open Lemma62 in
/-- **Round 4b, block E.** Bounded mollified `L²` norms along a subsequence give an `L²`
representative. -/
theorem mollifiedL2Rep : MollifiedL2Rep := by
  intro (F : ℂ → ℂ) hF (ψ : ℝ → ℝ) hψ _ hψ1 (δ : ℝ) hδ hK
  obtain ⟨K, hK⟩ := hK
  refine ⟨Real.sqrt K, fun (φ : ℝ → ℝ) (hφ : IsTest φ) (hφs : tsupport φ ⊆ Ioo (-δ) δ) => ?_⟩
  have hpos : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun (n : ℕ) => by positivity
  obtain ⟨Cφ, hCφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  -- `∫ φ (u * ψ_n) = ⟨u, T_n⟩`
  have hswap : ∀ n : ℕ, (∫ t : ℝ, (φ t : ℂ) *
      lapPair F 1 (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))) =
      lapPair F 1 (fun v : ℝ => ∫ t : ℝ, φ t * ((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))) :=
    fun (n : ℕ) => (pairingIntegralSwap F hF _ φ (isTest_scale hψ n) hφ.1.continuous.measurable
      ⟨Cφ, fun (t : ℝ) => by simpa using hCφ t⟩ hφ.2).2
  -- `T_n` is `φ` mollified by the reflection of `ψ` at scale `2^{-n}`
  have hψr : IsTest (fun w : ℝ => ψ (-w)) := by
    have := (testClosure ψ hψ).2.2.1 0
    simpa using this
  have hψr1 : (∫ v : ℝ, ψ (-v)) = 1 := by
    rw [integral_neg_eq_self (fun v : ℝ => ψ v)]
    exact hψ1
  have hmoll := mollifierPairing F hF (fun w : ℝ => ψ (-w)) φ hψr hφ hψr1
  have hε : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun (n : ℕ) => ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    · exact inv_pos.2 (hpos n)
  have hT : ∀ n : ℕ, (fun v : ℝ => ∫ s : ℝ,
      ((2 : ℝ) ^ n)⁻¹⁻¹ * (fun w : ℝ => ψ (-w)) (s / ((2 : ℝ) ^ n)⁻¹) * φ (v - s)) =
      fun v : ℝ => ∫ t : ℝ, φ t * ((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v))) := by
    intro (n : ℕ)
    funext (v : ℝ)
    have h := integral_sub_left_eq_self
      (fun t : ℝ => φ t * ((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))) volume v
    rw [← h]
    congr 1
    funext (s : ℝ)
    simp only [inv_inv, div_inv_eq_mul]
    have e : (2 : ℝ) ^ n * (v - s - v) = -(s * 2 ^ n) := by ring
    rw [e]
    ring
  have hlim : Tendsto (fun n : ℕ => ∫ t : ℝ, (φ t : ℂ) *
      lapPair F 1 (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))) atTop
      (𝓝 (lapPair F 1 φ)) := by
    refine (hmoll.comp hε).congr fun (n : ℕ) => ?_
    rw [Function.comp_apply, hT n, hswap n]
  -- Cauchy–Schwarz along the subsequence
  have hbound : ∀ n : ℕ, (∫ v in (-δ)..δ,
      ‖lapPair F 1 (fun s : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (v - s)))‖ ^ (2 : ℕ)) ≤ K →
      ‖∫ t : ℝ, (φ t : ℂ) *
        lapPair F 1 (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))‖ ≤
        Real.sqrt K * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ)) := by
    intro (n : ℕ) hn
    refine (norm_integral_mul_le hφ hδ hφs
      (continuous_lapPair_translate hF (isTest_scale hψ n))).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _)
  exact le_of_tendsto_of_frequently hlim.norm (hK.mono hbound)

/-! ## Lemma 6.2 -/

namespace Lemma62

/-- A centered Gaussian, of any variance (also `0`), is nonnegative with probability at least
`1/2`: by symmetry `P(X ≤ 0) = P(X ≥ 0)`, and the two events cover. -/
lemma half_le_gaussianReal_Ici (v : ℝ≥0) : (1 / 2 : ℝ≥0∞) ≤ gaussianReal 0 v (Ici 0) := by
  have hsymm : gaussianReal 0 v (Iic 0) = gaussianReal 0 v (Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext (x : ℝ)
    simp
  have hcover : (1 : ℝ≥0∞) ≤ gaussianReal 0 v (Ici 0) * 2 := by
    calc (1 : ℝ≥0∞) = gaussianReal 0 v univ := measure_univ.symm
      _ ≤ gaussianReal 0 v (Ici 0 ∪ Iic 0) := by
          refine measure_mono fun (x : ℝ) _ => ?_
          rcases le_total 0 x with hx | hx
          · exact Or.inl hx
          · exact Or.inr hx
      _ ≤ gaussianReal 0 v (Ici 0) + gaussianReal 0 v (Iic 0) := measure_union_le _ _
      _ = gaussianReal 0 v (Ici 0) * 2 := by rw [hsymm, mul_two]
  exact ENNReal.div_le_of_le_mul hcover

/-- `|√n n^θ e^{a}| ≥ 1` for `n ≥ 1`, `θ ≥ -1/2` and `Re a ≥ 0`. -/
lemma one_le_norm_seq {θ : ℝ} (hθ : -(1 / 2 : ℝ) ≤ θ) {n : ℕ} (hn : 1 ≤ n) {a : ℂ}
    (ha : 0 ≤ a.re) :
    1 ≤ ‖(Real.sqrt (n : ℝ) : ℂ) * ((((n : ℝ) : ℂ)) ^ (θ : ℂ) * Complex.exp a)‖ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, Complex.norm_exp]
  have h1 : Real.sqrt (n : ℝ) * (n : ℝ) ^ θ = (n : ℝ) ^ (1 / 2 + θ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hn0]
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + θ) := Real.one_le_rpow hn1 (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp a.re := Real.one_le_exp ha
  rw [← mul_assoc, h1]
  exact one_le_mul_of_one_le_of_one_le h2 h3

/-- The kernel identity behind `A = A_h + Q_{(h,b)} - Q_{(h,b)}(1)`, for `u > 0`, `u ≠ h`. -/
lemma kernel_split_h {h b : ℝ} (hhb : h < b) (z : ℂ) (u : ℝ) (hu : 0 < u) (huh : u ≠ h) :
    noiseKernelOn (Ioo 0 b) z u =
      noiseKernelOn (Ioo 0 h) z u + qKernelOn (Ioo h b) z u - qKernelOn (Ioo h b) 1 u := by
  simp only [noiseKernelOn, qKernelOn]
  rcases lt_or_gt_of_ne huh with h1 | h1
  · have m1 : u ∈ Ioo 0 b := ⟨hu, h1.trans hhb⟩
    have m2 : u ∈ Ioo 0 h := ⟨hu, h1⟩
    have m3 : u ∉ Ioo h b := fun h' : u ∈ Ioo h b => absurd h'.1 (not_lt.2 h1.le)
    simp only [indicator_of_mem m1, indicator_of_mem m2, indicator_of_notMem m3]
    ring
  · have m2 : u ∉ Ioo 0 h := fun h' : u ∈ Ioo 0 h => absurd h'.2 (not_lt.2 h1.le)
    by_cases h2 : u < b
    · have m1 : u ∈ Ioo 0 b := ⟨hu, h2⟩
      have m3 : u ∈ Ioo h b := ⟨h1, h2⟩
      simp only [indicator_of_mem m1, indicator_of_notMem m2, indicator_of_mem m3, noiseKernel,
        qKernel, one_mul, sub_div]
      ring
    · have m1 : u ∉ Ioo 0 b := fun h' : u ∈ Ioo 0 b => h2 h'.2
      have m3 : u ∉ Ioo h b := fun h' : u ∈ Ioo h b => h2 h'.2
      simp only [indicator_of_notMem m1, indicator_of_notMem m2, indicator_of_notMem m3]
      ring

/-- If `a_n = b_n c_n` eventually, `b_n → 0` and `c_n` converges, then `a_n → 0`. -/
lemma tendsto_zero_of_eq_mul {a b c : ℕ → ℂ} {c₀ : ℂ} (hab : ∀ᶠ n : ℕ in atTop, a n = b n * c n)
    (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 c₀)) : Tendsto a atTop (𝓝 0) := by
  have h := hb.mul hc
  rw [zero_mul] at h
  exact h.congr' (hab.mono fun (n : ℕ) (hn : a n = b n * c n) => hn.symm)

end Lemma62

open Lemma62 in
/-- **Round 4b, block E.** **Lemma 6.2.** -/
theorem lemma_6_2 : Lemma_6_2 := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (b : ℝ) (θ : ℝ) hb hθ (A : ℂ → Ω → ℂ) hAm hAd hAv
  have : IsProbabilityMeasure μ := hμ
  have hnre : ∀ n : ℕ, 0 < n → 0 < (((n : ℝ) : ℂ)).re := fun (n : ℕ) (hn : 0 < n) => by
    rw [Complex.ofReal_re]
    exact_mod_cast hn
  -- the event `T_b = {√n 𝓡_{j,b}(n) → 0}`
  obtain ⟨T, hT⟩ : ∃ T : Set Ω, T = {x : Ω | Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) : ℂ) *
      ((((n : ℝ) : ℂ)) ^ (θ : ℂ) * Complex.exp (A ((n : ℝ) : ℂ) x))) atTop (𝓝 0)} := ⟨_, rfl⟩
  have hAz : ∀ z : ℂ, Measurable (A z) := fun (z : ℂ) => hAm.comp measurable_prodMk_right
  have hseqm : ∀ n : ℕ, Measurable (fun x : Ω => (Real.sqrt (n : ℝ) : ℂ) *
      ((((n : ℝ) : ℂ)) ^ (θ : ℂ) * Complex.exp (A ((n : ℝ) : ℂ) x))) :=
    fun (n : ℕ) => ((hAz _).cexp.const_mul _).const_mul _
  have hTm : MeasurableSet T := by
    rw [hT]
    exact measurableSet_tendsto (𝓝 0) hseqm
  -- `T_b` agrees almost surely with the same event for the noise on `(0, h)`, `h < b`
  have hcomp : ∀ h : ℝ, 0 < h → h < b → ∃ E' : Set Ω,
      MeasurableSet[noiseSigma W (Ioo 0 h)] E' ∧ T =ᵐ[μ] E' := by
    intro (h : ℝ) hh0 hhb
    obtain ⟨G, hGm, -, hGv⟩ := noiseGVersionOn Ω μ hμ m W hW isReal j noiseKernel (Ioo 0 h)
      measurableSet_Ioo (fun (z : ℂ) _ => noiseKernelDominated.1 z)
      (fun (u : ℝ) _ => (noiseKernelDominated.2.1 u).differentiableOn) noiseKernelDominated.2.2
    have hGz : ∀ z : ℂ, Measurable[noiseSigma W (Ioo 0 h)] (G z) := fun (z : ℂ) =>
      hGm.comp (@measurable_prodMk_right Ω ℂ (noiseSigma W (Ioo 0 h)) (borel ℂ) z)
    refine ⟨{x : Ω | Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) : ℂ) *
      ((((n : ℝ) : ℂ)) ^ (θ : ℂ) * Complex.exp (G ((n : ℝ) : ℂ) x))) atTop (𝓝 0)}, ?_, ?_⟩
    · exact @measurableSet_tendsto Ω ℂ ℕ (noiseSigma W (Ioo 0 h)) _ _ atTop _ (𝓝 0) _ _ _
        (fun (n : ℕ) => ((hGz _).cexp.const_mul _).const_mul _)
    have hSd : Ioo h b ⊆ Ici h := fun (u : ℝ) (hu : u ∈ Ioo h b) => le_of_lt hu.1
    have h1re : (0 : ℝ) < (1 : ℂ).re := by simp
    have hq := qDecay Ω μ hμ m W hW isReal j h b hh0 hhb
      (fun (z : ℂ) (x : Ω) => noiseGval isReal W j (qKernelOn (Ioo h b) z) x)
      (fun (z : ℂ) _ => EventuallyEq.rfl)
    have hsplit : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → A ((n : ℝ) : ℂ) x = G ((n : ℝ) : ℂ) x +
        noiseGval isReal W j (qKernelOn (Ioo h b) ((n : ℝ) : ℂ)) x -
        noiseGval isReal W j (qKernelOn (Ioo h b) 1) x := by
      rw [ae_all_iff]
      intro (n : ℕ)
      by_cases hn : 0 < n
      · have hz := hnre n hn
        have hker : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
            noiseKernelOn (Ioo 0 b) ((n : ℝ) : ℂ) u = noiseKernelOn (Ioo 0 h) ((n : ℝ) : ℂ) u +
              qKernelOn (Ioo h b) ((n : ℝ) : ℂ) u - qKernelOn (Ioo h b) 1 u := by
          have hne : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ≠ h :=
            ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton h))
          filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with (u : ℝ) huh hu
          exact kernel_split_h hhb _ u hu huh
        have hlin := NoiseRestrict.noiseGval_add_sub (μ := μ) hW isReal j
          (noiseKernelOn (Ioo 0 b) ((n : ℝ) : ℂ)) (noiseKernelOn (Ioo 0 h) ((n : ℝ) : ℂ))
          (qKernelOn (Ioo h b) ((n : ℝ) : ℂ)) (qKernelOn (Ioo h b) 1)
          ((noiseKernelBound.1 _ hz).indicator measurableSet_Ioo.nullMeasurableSet)
          (Split.memLp_qKernelOn (Ioo h b) measurableSet_Ioo h hh0 hSd _ hz)
          (Split.memLp_qKernelOn (Ioo h b) measurableSet_Ioo h hh0 hSd 1 h1re) hker
        filter_upwards [hAv _ hz, hGv _ hz, hlin] with (x : Ω) e1 e2 e3 _
        rw [e1, e3, e2]
        rfl
      · exact Eventually.of_forall fun (x : Ω) (hn' : 0 < n) => absurd hn' hn
    rw [eventuallyEqSet_iff]
    filter_upwards [hq, hsplit] with (x : Ω) hqx hsx
    have hqx' : Tendsto (fun n : ℕ =>
        noiseGval isReal W j (qKernelOn (Ioo h b) ((n : ℝ) : ℂ)) x) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_natCast] using hqx
    have he1 : Tendsto (fun n : ℕ => Complex.exp
        (noiseGval isReal W j (qKernelOn (Ioo h b) ((n : ℝ) : ℂ)) x)) atTop (𝓝 1) := by
      have := (Complex.continuous_exp.tendsto 0).comp hqx'
      rw [Complex.exp_zero] at this
      exact this
    have he2 : Tendsto (fun n : ℕ => Complex.exp
        (-noiseGval isReal W j (qKernelOn (Ioo h b) ((n : ℝ) : ℂ)) x)) atTop (𝓝 1) := by
      have := (Complex.continuous_exp.tendsto 0).comp hqx'.neg
      rw [Complex.exp_zero] at this
      exact this
    rw [hT]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hTx
      refine tendsto_zero_of_eq_mul ?_ hTx
        (he2.mul_const (Complex.exp (noiseGval isReal W j (qKernelOn (Ioo h b) 1) x)))
      filter_upwards [eventually_gt_atTop 0] with (n : ℕ) hn
      rw [hsx n hn, Complex.exp_sub, Complex.exp_add, Complex.exp_neg]
      field_simp
    · intro hEx
      refine tendsto_zero_of_eq_mul ?_ hEx
        (he1.mul_const (Complex.exp (-noiseGval isReal W j (qKernelOn (Ioo h b) 1) x)))
      filter_upwards [eventually_gt_atTop 0] with (n : ℕ) hn
      rw [hsx n hn, Complex.exp_sub, Complex.exp_add, Complex.exp_neg]
      field_simp
  -- zero-one law
  have h01 : μ T = 0 ∨ μ T = 1 := by
    refine tailZeroOne Ω μ (2 * m) W hW (b / 2) (by positivity) T fun (k : ℕ) => ?_
    have hk : b / 2 / 2 ^ k ≤ b / 2 := div_le_self (by positivity) (one_le_pow₀ one_le_two)
    exact hcomp (b / 2 / 2 ^ k) (by positivity) (by linarith)
  -- `μ T_b < 1`: otherwise `√n 𝓡_{j,b}(n) → 0` in probability, but `P(|√n 𝓡_{j,b}(n)| ≥ 1) ≥ 1/2`
  have hT1 : μ T ≠ 1 := by
    intro h1
    have hTae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) : ℂ) *
        ((((n : ℝ) : ℂ)) ^ (θ : ℂ) * Complex.exp (A ((n : ℝ) : ℂ) x))) atTop (𝓝 0) := by
      have h2 : μ Tᶜ = 0 := (prob_compl_eq_zero_iff hTm).2 h1
      have h3 : ∀ᵐ x ∂μ, x ∈ T := by
        rw [ae_iff]
        exact h2
      filter_upwards [h3] with (x : Ω) hx
      rw [hT] at hx
      exact hx
    have hin := tendstoInMeasure_of_tendsto_ae (g := fun _ : Ω => (0 : ℂ))
      (fun (n : ℕ) => (hseqm n).aestronglyMeasurable) hTae
    rw [tendstoInMeasure_iff_norm] at hin
    have hlim := hin 1 one_pos
    have key : (1 / 2 : ℝ≥0∞) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 1] with (n : ℕ) hn
      have hz := hnre n (by omega)
      have hκ : MemLp (noiseKernelOn (Ioo 0 b) ((n : ℝ) : ℂ)) 2
          (volume.restrict (Ioi (0 : ℝ))) :=
        (noiseKernelBound.1 _ hz).indicator measurableSet_Ioo.nullMeasurableSet
      have hlaw := Lemma52.hasLaw_re_noiseGval hW isReal j _ hκ
      calc (1 / 2 : ℝ≥0∞) ≤ gaussianReal 0 (Real.toNNReal
            (Lemma52.varOne isReal j (noiseKernelOn (Ioo 0 b) ((n : ℝ) : ℂ)))) (Ici 0) :=
            half_le_gaussianReal_Ici _
        _ = μ ((fun x : Ω =>
            (noiseGval isReal W j (noiseKernelOn (Ioo 0 b) ((n : ℝ) : ℂ)) x).re) ⁻¹' Ici 0) := by
          rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici]
        _ = μ {x : Ω | 0 ≤ (A ((n : ℝ) : ℂ) x).re} := by
          refine measure_congr ?_
          filter_upwards [hAv _ hz] with (x : Ω) hx
          show (0 ≤ (noiseGval isReal W j (noiseKernelOn (Ioo 0 b) ((n : ℝ) : ℂ)) x).re) ↔
            (0 ≤ (A ((n : ℝ) : ℂ) x).re)
          rw [hx]
        _ ≤ _ := by
          refine measure_mono fun (x : Ω) (hx : 0 ≤ (A ((n : ℝ) : ℂ) x).re) => ?_
          simp only [Set.mem_ofPred_eq, sub_zero]
          exact one_le_norm_seq hθ hn hx
    have hpos : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
    exact absurd key (not_le.2 hpos)
  have hT0 : μ T = 0 := h01.resolve_right hT1
  -- conclusion: off `T_b` and the admissibility null set
  have hadm : ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z x)) := by
    filter_upwards [Split.ae_admissible_exp_A hμ hW isReal j b A hAm hAd hAv] with (x : Ω) hx
    exact Split.admissible_mul (Split.admissible_cpow θ) hx
  filter_upwards [hadm, measure_eq_zero_iff_ae_notMem.1 hT0] with (x : Ω) hx hxT
  intro (P : Polynomial ℂ) hP (δ : ℝ) hδ hrep
  apply hxT
  have h1 := l2RepPoly _ hx P hP δ (δ / 2) (by linarith) (by linarith) hrep
  have h2 := (valueFromL2Rep _ hx (δ / 2) (by linarith) h1).comp tendsto_natCast_atTop_atTop
  rw [hT]
  exact h2

end

end LocalSigns
