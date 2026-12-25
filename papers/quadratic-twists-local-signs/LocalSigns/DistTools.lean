import LocalSigns.Interfaces3b

/-!
# Tools for convergence in distribution under varying measures (round 3b, block G)

Proved here, for the targets of block G of `Interfaces3b.lean`:

* `tendstoInDistLawCongr : TendstoInDistLawCongr`: the limit enters `TendstoInDistribution` only
  through its law.
* `auxProbBridge : AuxProbBridge`: under a probability weight, `auxProb` is the finite sum of
  point masses `∑_D w_D δ_D`; every subset of `ℤ` is measurable and every function is integrable
  against a point mass.
* `slutskyVarying : SlutskyVarying` and `approxDist : ApproxDist` (Billingsley, Theorem 3.2).
  Both go through bounded Lipschitz functions (`tendsto_iff_forall_lipschitz_integral_tendsto`,
  valid along any countably generated filter, packaged as
  `DistTools.tendstoInDistribution_of_lipschitz` and `DistTools.tendsto_integral_of_lipschitz`)
  and the estimate `|E F(A) - E F(B)| ≤ L ε + M P(ε ≤ ‖A - B‖)` for `F` with oscillation at most
  `M` and Lipschitz constant `L` (`DistTools.abs_integral_sub_le`, the estimate in mathlib's proof
  of `tendstoInDistribution_of_tendstoInMeasure_sub`, there for one fixed measure). For
  `approxDist`, split `|E F(U_X) - E F(Z)|` through `E F(V_{N,X})` and `E F(VL_N)`: choose `ε`
  with `L ε` small, then `N ≥ N₀(ε, δ)` with `|E F(VL_N) - E F(Z)|` small, then `X` large.
* `cramerWoldVarying : CramerWoldVarying`. On a finite-dimensional real inner product space
  (`DistTools.tendstoInDistribution_of_inner`): pass from `X → ∞` in `ℝ` to sequences
  (`tendsto_of_seq_tendsto`), then use Lévy's theorem
  (`ProbabilityMeasure.tendsto_of_tendsto_charFun` and
  `ProbabilityMeasure.tendsto_iff_tendsto_charFun`, for sequences) with
  `charFun_map_eq_charFun_map_inner_one`. Real vectors go to `EuclideanSpace ℝ (Fin n)` and complex
  vectors to `EuclideanSpace ℂ (Fin n)` with its real inner product
  `⟪v, t⟫ = ∑ Re(conj(t_k) v_k)` (so `γ = conj t`), through `EuclideanSpace.equiv` and
  `TendstoInDistribution.continuous_comp` with its inverse.
* `riemannSumConv : RiemannSumConv`. If `g` varies by at most `η` over steps `2R/N`, the left
  Riemann sum is within `2Rη` of the integral (`DistTools.norm_integral_sub_riemannSum_le`).
  Part 1: uniform continuity on `[-R, R]`. Part 2: `‖F(t) - F(s)‖ ≤ √(|t - s| M)` by the
  fundamental theorem of calculus and Cauchy–Schwarz on intervals
  (`DistTools.sq_intervalIntegral_le`, by a discriminant), hence `‖F‖ ≤ √(RM) ≤ √(2RM)` from
  `F(0) = 0`, and `‖e^a - e^b‖ ≤ e^{3B} ‖a - b‖` for `‖a‖, ‖b‖ ≤ B`
  (`DistTools.norm_cexp_sub_cexp_le`). The constants depend only on `R`, `h`, `M`, `ε`.
* `lapPairFunctionC : LapPairFunctionC`: the proof of `lapPairFunction` (`LaplaceFunction.lean`)
  with complex `Z`: `testLaplaceDecay` makes `t ↦ Λ_φ(1+it)` integrable, so the integrand
  `e^{-(1+it)u} Z(u) Λ_φ(1+it)` is integrable on `ℝ²` (its norm is `|e^{-u} Z(u)| |Λ_φ(1+it)|`);
  Fubini and Fourier inversion (`LaplaceFunction.integral_exp_mul_testLaplace`) conclude.

No interface statement needed a change. Helper declarations are in the namespace
`LocalSigns.DistTools`.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-! ## The law of the limit -/

/-- **Round 3b, `DistTools.lean`.** The limit can be replaced by a random variable with the same
law on another probability space. -/
theorem tendstoInDistLawCongr : TendstoInDistLawCongr := by
  intro E _ _ _ Ω _ μ _ Ω' _ μ' _ Ω'' _ μ'' _ U Z Z' h hZ' hmap
  refine ⟨h.forall_aemeasurable, hZ', ?_⟩
  convert h.tendsto using 2
  congr 1
  exact Subtype.ext hmap

/-! ## The auxiliary weights as a measure -/

/-- **Round 3b, `DistTools.lean`.** Measures, lower integrals and Bochner integrals under
`auxProb` are the weighted sums. -/
theorem auxProbBridge : AuxProbBridge := by
  intro X w hw hsum
  have hP : auxProb w X = ∑ D ∈ auxRange X, ENNReal.ofReal (w D) • Measure.dirac D := by
    rw [auxProb, ite_eq_left ⟨hw, hsum⟩]
  refine ⟨fun S : Set ℤ => ?_, fun f : ℤ → ℝ≥0∞ => ?_, fun E _ _ _ f => ?_⟩
  · rw [hP, FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter,
      ENNReal.ofReal_sum_of_nonneg (fun D _ => by split_ifs <;> simp [hw D])]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases hD : D ∈ S
    · simp [hD]
    · simp [hD]
  · rw [hP, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  · rw [hP, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun D _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw D)]
    · intro D _
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      exact integrable_dirac eNorm_lt_top

/-! ## Bounded Lipschitz functions -/

namespace DistTools

/-- For `F` with oscillation at most `M` and Lipschitz constant `L`, random variables `A, B` on a
probability space and `ε ≥ 0`: `|∫ F ∘ A - ∫ F ∘ B| ≤ L ε + M P(ε ≤ ‖A - B‖)` (the estimate in
the proof of mathlib's `tendstoInDistribution_of_tendstoInMeasure_sub`). -/
lemma abs_integral_sub_le {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Ω → E} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    {F : E → ℝ} {M : ℝ} (hM : ∀ x y : E, dist (F x) (F y) ≤ M) {L : ℝ≥0}
    (hL : LipschitzWith L F) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω : Ω, F (A ω) ∂P - ∫ ω : Ω, F (B ω) ∂P| ≤
      L * ε + M * P.real {ω : Ω | ε ≤ ‖A ω - B ω‖} := by
  have hF_cont : Continuous F := hL.continuous
  have h_int_A : Integrable (fun x : Ω => F (A x)) P := by
    refine Integrable.of_bound (by fun_prop) (‖F 0‖ + M) (ae_of_all _ fun a => ?_)
    specialize hM (A a) 0
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (A a)) (F 0)).trans hM
  have h_int_B : Integrable (fun x : Ω => F (B x)) P := by
    refine Integrable.of_bound (by fun_prop) (‖F 0‖ + M) (ae_of_all _ fun a => ?_)
    specialize hM (B a) 0
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (B a)) (F 0)).trans hM
  have h_int_sub : Integrable (fun a : Ω => ‖F (A a) - F (B a)‖) P := by
    rw [integrable_norm_iff (by fun_prop)]
    exact h_int_A.sub h_int_B
  rw [← integral_sub h_int_A h_int_B, ← Real.norm_eq_abs]
  calc ‖∫ a, F (A a) - F (B a) ∂P‖
  _ ≤ ∫ a, ‖F (A a) - F (B a)‖ ∂P := norm_integral_le_integral_norm _
  _ = ∫ a in {x : Ω | ‖A x - B x‖ < ε}, ‖F (A a) - F (B a)‖ ∂P
      + ∫ a in {x : Ω | ε ≤ ‖A x - B x‖}, ‖F (A a) - F (B a)‖ ∂P := by
    symm
    simp_rw [← not_lt]
    refine integral_add_compl₀ ?_ h_int_sub
    exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
  _ ≤ ∫ a in {x : Ω | ‖A x - B x‖ < ε}, (L : ℝ) * ε ∂P
      + ∫ a in {x : Ω | ε ≤ ‖A x - B x‖}, M ∂P := by
    gcongr ?_ + ?_
    · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
      · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
      · exact fun x hx => hL.norm_sub_le_of_le hx.le
    · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a => ?_
      rw [← dist_eq_norm]
      exact hM _ _
  _ = L * ε * P.real {x : Ω | ‖A x - B x‖ < ε}
      + M * P.real {ω : Ω | ε ≤ ‖A ω - B ω‖} := by
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      smul_eq_mul]
    ring
  _ ≤ L * ε + M * P.real {ω : Ω | ε ≤ ‖A ω - B ω‖} := by
    have : (L : ℝ) * ε * P.real {x : Ω | ‖A x - B x‖ < ε} ≤ L * ε :=
      mul_le_of_le_one_right (by positivity) measureReal_le_one
    linarith

variable {ι : Type*} {E : Type*} {Ω : ι → Type*} [∀ i : ι, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i : ι, IsProbabilityMeasure (μ i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [MeasurableSpace E] {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}

/-- Convergence in distribution from the convergence of the expectations of bounded Lipschitz
functions, along any countably generated filter and for varying measures. -/
lemma tendstoInDistribution_of_lipschitz [PseudoEMetricSpace E] [OpensMeasurableSpace E]
    [l.IsCountablyGenerated] (hX : ∀ i : ι, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ')
    (h : ∀ F : E → ℝ, (∃ C : ℝ, ∀ x y : E, dist (F x) (F y) ≤ C) →
      (∃ L : ℝ≥0, LipschitzWith L F) →
      Tendsto (fun i : ι => ∫ ω : Ω i, F (X i ω) ∂(μ i)) l (𝓝 (∫ ω : Ω', F (Z ω) ∂μ'))) :
    TendstoInDistribution X l Z μ μ' := by
  refine ⟨hX, hZ, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun F hFb hFL => ?_
  have hFc : Continuous F := hFL.choose_spec.continuous
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map hZ hFc.aestronglyMeasurable]
  simp_rw [fun i : ι => integral_map (hX i) hFc.aestronglyMeasurable]
  exact h F hFb hFL

/-- Under convergence in distribution, the expectations of bounded Lipschitz functions
converge. -/
lemma tendsto_integral_of_lipschitz [PseudoEMetricSpace E] [OpensMeasurableSpace E]
    [l.IsCountablyGenerated] (hXZ : TendstoInDistribution X l Z μ μ') {F : E → ℝ}
    (hFb : ∃ C : ℝ, ∀ x y : E, dist (F x) (F y) ≤ C) (hFL : ∃ L : ℝ≥0, LipschitzWith L F) :
    Tendsto (fun i : ι => ∫ ω : Ω i, F (X i ω) ∂(μ i)) l (𝓝 (∫ ω : Ω', F (Z ω) ∂μ')) := by
  have h := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto) F hFb hFL
  have hFc : Continuous F := hFL.choose_spec.continuous
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [integral_map hXZ.aemeasurable_limit hFc.aestronglyMeasurable] at h
  simp_rw [fun i : ι => integral_map (hXZ.forall_aemeasurable i) hFc.aestronglyMeasurable] at h
  exact h

end DistTools

open DistTools

/-! ## Slutsky's lemma and the approximation theorem -/

/-- **Round 3b, `DistTools.lean`.** Slutsky's lemma for laws under measures that vary with
`X`. -/
theorem slutskyVarying : SlutskyVarying := by
  intro E _ _ _ _ Ω _ μ _ Ω' _ μ' _ U V Z hU hV hUV
  refine tendstoInDistribution_of_lipschitz hV hU.aemeasurable_limit ?_
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hUF := tendsto_integral_of_lipschitz hU ⟨M, hM⟩ ⟨L, hL⟩
  rw [Metric.tendsto_nhds] at hUF ⊢
  intro η hη
  set ε : ℝ := η / (4 * ((L : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hLε : (L : ℝ) * ε < η / 4 := by
    rw [hε_def, mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [L.coe_nonneg]
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM 0 0)
  set δ : ℝ := η / (4 * (M + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hMδ : M * δ < η / 4 := by
    rw [hδ_def, mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hP := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hUV ε hε)
  rw [ENNReal.toReal_zero] at hP
  filter_upwards [hUF (η / 2) (by positivity), hP.eventually (gt_mem_nhds hδ)] with X h1 h2
  have h3 := abs_integral_sub_le (μ X) (hV X) (hU.forall_aemeasurable X) hM hL hε.le
  rw [Real.dist_eq] at h1 ⊢
  have h2' : (μ X).real {x : Ω X | ε ≤ ‖V X x - U X x‖} < δ := h2
  calc |∫ ω, F (V X ω) ∂(μ X) - ∫ ω, F (Z ω) ∂μ'|
      ≤ |∫ ω, F (V X ω) ∂(μ X) - ∫ ω, F (U X ω) ∂(μ X)| +
        |∫ ω, F (U X ω) ∂(μ X) - ∫ ω, F (Z ω) ∂μ'| := abs_sub_le _ _ _
    _ < η := by
        have : M * (μ X).real {x : Ω X | ε ≤ ‖V X x - U X x‖} ≤ M * δ :=
          mul_le_mul_of_nonneg_left h2'.le hM0
        linarith

/-- **Round 3b, `DistTools.lean`.** The approximation theorem (Billingsley, Theorem 3.2) for
measures that vary with `X`. -/
theorem approxDist : ApproxDist := by
  intro E _ _ _ _ Ω _ μ _ Ω' _ μ' _ U V VL Z hU hV hVL hUV
  refine tendstoInDistribution_of_lipschitz hU hVL.aemeasurable_limit ?_
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := η / (4 * ((L : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hLε : (L : ℝ) * ε < η / 4 := by
    rw [hε_def, mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [L.coe_nonneg]
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM 0 0)
  set δ : ℝ := η / (4 * (M + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hMδ : M * δ < η / 4 := by
    rw [hδ_def, mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hUV ε hε δ hδ
  have hVLF := Metric.tendsto_nhds.mp (tendsto_integral_of_lipschitz hVL ⟨M, hM⟩ ⟨L, hL⟩)
    (η / 4) (by positivity)
  obtain ⟨N, hN, hNlt⟩ := ((eventually_ge_atTop N₀).and hVLF).exists
  have hVF := Metric.tendsto_nhds.mp (tendsto_integral_of_lipschitz (hV N) ⟨M, hM⟩ ⟨L, hL⟩)
    (η / 4) (by positivity)
  filter_upwards [hN₀ N hN, hVF] with X h1 h2
  have h3 := abs_integral_sub_le (μ X) (hU X) ((hV N).forall_aemeasurable X) hM hL hε.le
  have h1' : (μ X).real {x : Ω X | ε ≤ ‖U X x - V N X x‖} ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hδ.le h1
  rw [Real.dist_eq] at h2 hNlt ⊢
  calc |∫ ω, F (U X ω) ∂(μ X) - ∫ ω, F (Z ω) ∂μ'|
      ≤ |∫ ω, F (U X ω) ∂(μ X) - ∫ ω, F (V N X ω) ∂(μ X)| +
        |∫ ω, F (V N X ω) ∂(μ X) - ∫ ω, F (VL N ω) ∂μ'| +
        |∫ ω, F (VL N ω) ∂μ' - ∫ ω, F (Z ω) ∂μ'| := by
          have e1 := abs_sub_le (∫ ω, F (U X ω) ∂(μ X)) (∫ ω, F (V N X ω) ∂(μ X))
            (∫ ω, F (Z ω) ∂μ')
          have e2 := abs_sub_le (∫ ω, F (V N X ω) ∂(μ X)) (∫ ω, F (VL N ω) ∂μ')
            (∫ ω, F (Z ω) ∂μ')
          linarith
    _ < η := by
        have : M * (μ X).real {x : Ω X | ε ≤ ‖U X x - V N X x‖} ≤ M * δ :=
          mul_le_mul_of_nonneg_left h1' hM0
        linarith

/-! ## The Cramér–Wold criterion -/

namespace DistTools

/-- The Cramér–Wold criterion on a finite-dimensional real inner product space, for measures
that vary with the real index `X → ∞`: Lévy's theorem along every sequence `X_k → ∞`. -/
lemma tendstoInDistribution_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℝ → Type*} [∀ X : ℝ, MeasurableSpace (Ω X)] {μ : (X : ℝ) → Measure (Ω X)}
    [∀ X : ℝ, IsProbabilityMeasure (μ X)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {V : (X : ℝ) → Ω X → E} {V' : Ω' → E} (hV : ∀ X : ℝ, AEMeasurable (V X) (μ X))
    (hV' : AEMeasurable V' μ')
    (h : ∀ t : E, TendstoInDistribution (fun (X : ℝ) (x : Ω X) => ⟪V X x, t⟫) atTop
      (fun x : Ω' => ⟪V' x, t⟫) μ μ') :
    TendstoInDistribution V atTop V' μ μ' := by
  refine ⟨hV, hV', ?_⟩
  apply tendsto_of_seq_tendsto
  intro x hx
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have h1 := (h t).tendsto.comp hx
  have h2 : Tendsto (fun n : ℕ => charFun ((μ (x n)).map (fun y : Ω (x n) => ⟪V (x n) y, t⟫)) 1)
      atTop (𝓝 (charFun (μ'.map (fun y : Ω' => ⟪V' y, t⟫)) 1)) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h1 1
  show Tendsto (fun n : ℕ => charFun ((μ (x n)).map (V (x n))) t) atTop
    (𝓝 (charFun (μ'.map V') t))
  rw [charFun_map_eq_charFun_map_inner_one hV']
  refine h2.congr fun n : ℕ => ?_
  rw [charFun_map_eq_charFun_map_inner_one (hV (x n))]

end DistTools

/-- **Round 3b, `DistTools.lean`.** The Cramér–Wold criterion for measures that vary with `X`,
for real and complex vectors. -/
theorem cramerWoldVarying : CramerWoldVarying := by
  intro n Ω _ μ _ Ω' _ μ' _
  constructor
  · intro V V' hV hV' h
    set e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
      with he
    have hW : TendstoInDistribution (fun (X : ℝ) (x : Ω X) => e (V X x)) atTop
        (fun x : Ω' => e (V' x)) μ μ' := by
      refine tendstoInDistribution_of_inner
        (fun X : ℝ => e.continuous.measurable.comp_aemeasurable (hV X))
        (e.continuous.measurable.comp_aemeasurable hV') fun t : EuclideanSpace ℝ (Fin n) => ?_
      have key : ∀ v : Fin n → ℝ, ⟪e v, t⟫ = ∑ k : Fin n, t k * v k := by
        intro v
        simp [he, PiLp.inner_apply]
      simp_rw [key]
      exact h fun k : Fin n => t k
    have := hW.continuous_comp e.symm.continuous
    simpa [Function.comp_def] using this
  · intro V V' hV hV' h
    set e : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm
      with he
    have hW : TendstoInDistribution (fun (X : ℝ) (x : Ω X) => e (V X x)) atTop
        (fun x : Ω' => e (V' x)) μ μ' := by
      refine tendstoInDistribution_of_inner
        (fun X : ℝ => e.continuous.measurable.comp_aemeasurable (hV X))
        (e.continuous.measurable.comp_aemeasurable hV') fun t : EuclideanSpace ℂ (Fin n) => ?_
      have key : ∀ v : Fin n → ℂ,
          ⟪e v, t⟫ = ∑ k : Fin n, ((starRingEnd ℂ) (t k) * v k).re := by
        intro v
        simp [he, PiLp.inner_apply]
      simp_rw [key]
      exact h fun k : Fin n => (starRingEnd ℂ) (t k)
    have := hW.continuous_comp e.symm.continuous
    simpa [Function.comp_def] using this

/-! ## Riemann sums -/

namespace DistTools

/-- Riemann sums: if `g` is continuous on `[-R, R]` and varies by at most `η` over steps of
length `2R/N`, the left Riemann sum is within `2Rη` of the integral. -/
lemma norm_integral_sub_riemannSum_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc (-R) R)) {η : ℝ}
    (hη : ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, |t - s| ≤ 2 * R / N → ‖g t - g s‖ ≤ η) :
    ‖(∫ t in (-R)..R, g t) - riemannSum R N g‖ ≤ 2 * R * η := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set a : ℕ → ℝ := fun k : ℕ => -R + 2 * R * (k : ℝ) / (N : ℝ) with ha
  have ha0 : a 0 = -R := by simp [ha]
  have haN : a N = R := by
    simp only [ha]
    field_simp
    ring
  have hstep : ∀ k : ℕ, a (k + 1) - a k = 2 * R / N := by
    intro k
    simp only [ha]
    push_cast
    field_simp
    ring
  have hδ : 0 < 2 * R / N := by positivity
  have hle : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k
    have := hstep k
    linarith
  have hmem : ∀ k : ℕ, k ≤ N → a k ∈ Icc (-R) R := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    have h0 : 0 ≤ 2 * R * (k : ℝ) / N := by positivity
    have h1 : 2 * R * (k : ℝ) / N ≤ 2 * R := by
      rw [div_le_iff₀ hNr]
      nlinarith
    constructor
    · simp only [ha]
      linarith
    · simp only [ha]
      linarith
  have hsub : ∀ k : ℕ, k < N → Icc (a k) (a (k + 1)) ⊆ Icc (-R) R := by
    intro k hk t ht
    exact ⟨(hmem k hk.le).1.trans ht.1, ht.2.trans (hmem (k + 1) hk).2⟩
  have hint : ∀ k < N, IntervalIntegrable g volume (a k) (a (k + 1)) := by
    intro k hk
    refine ContinuousOn.intervalIntegrable (hg.mono ?_)
    rw [uIcc_of_le (hle k)]
    exact hsub k hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum
  have hRS : riemannSum R N g = ∑ k ∈ Finset.range N, ((2 * R / N : ℝ) : ℂ) * g (a k) := by
    unfold riemannSum
    rw [Finset.mul_sum]
  rw [← hsum, hRS, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N, ‖(∫ t in a k..a (k + 1), g t) -
      ((2 * R / N : ℝ) : ℂ) * g (a k)‖ ≤ η * (2 * R / N) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have heq : (∫ t in a k..a (k + 1), g t) - ((2 * R / N : ℝ) : ℂ) * g (a k) =
        ∫ t in a k..a (k + 1), (g t - g (a k)) := by
      rw [intervalIntegral.integral_sub (hint k hk) intervalIntegrable_const,
        intervalIntegral.integral_const, hstep, Complex.real_smul]
    rw [heq]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := η) (f := fun t : ℝ => g t - g (a k)) ?_
    · rwa [hstep, abs_of_pos hδ] at hb
    · intro t ht
      rw [uIoc_of_le (hle k)] at ht
      have htm : t ∈ Icc (-R) R := hsub k hk ⟨ht.1.le, ht.2⟩
      refine hη (a k) (hmem k hk.le) t htm ?_
      rw [abs_of_nonneg (by linarith [ht.1])]
      have := hstep k
      linarith [ht.2]
  calc ‖∑ k ∈ Finset.range N, ((∫ t in a k..a (k + 1), g t) -
        ((2 * R / N : ℝ) : ℂ) * g (a k))‖
      ≤ ∑ k ∈ Finset.range N, ‖(∫ t in a k..a (k + 1), g t) -
        ((2 * R / N : ℝ) : ℂ) * g (a k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, η * (2 * R / N) := Finset.sum_le_sum hterm
    _ = 2 * R * η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Choosing the number of points: `2R/δ < N₀ ≤ N` gives `N > 0` and `2R/N < δ`. -/
lemma step_lt {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {N₀ N : ℕ} (hN₀ : 2 * R / δ < N₀)
    (hN : N₀ ≤ N) : 0 < N ∧ 2 * R / N < δ := by
  have hN0r : (0 : ℝ) < N₀ := lt_of_le_of_lt (by positivity) hN₀
  have hNr : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := hN0r.trans_le hNr
  refine ⟨by exact_mod_cast hNpos, ?_⟩
  rw [div_lt_iff₀ hNpos]
  rw [div_lt_iff₀ hδ] at hN₀
  nlinarith

/-- Cauchy–Schwarz on an interval: `(∫_a^b u)² ≤ (b - a) ∫_a^b u²` for `u` continuous on
`[a, b]` (the quadratic `x ↦ ∫_a^b (u - x)²` is nonnegative, so its discriminant is not
positive). -/
lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) :
    (∫ t in a..b, u t) ^ 2 ≤ (b - a) * ∫ t in a..b, u t ^ 2 := by
  have hu' : ContinuousOn u (uIcc a b) := by rwa [uIcc_of_le hab]
  have hu1 : IntervalIntegrable u volume a b := hu'.intervalIntegrable
  have hu2 : IntervalIntegrable (fun t : ℝ => u t ^ 2) volume a b :=
    (hu'.pow 2).intervalIntegrable
  have key : ∀ x : ℝ, 0 ≤ (b - a) * (x * x) + (-2 * ∫ t in a..b, u t) * x +
      ∫ t in a..b, u t ^ 2 := by
    intro x
    have h1 : (∫ t in a..b, (2 * x) * u t) ≤ ∫ t in a..b, (x ^ 2 + u t ^ 2) := by
      apply intervalIntegral.integral_mono_on hab (hu1.const_mul _)
        (intervalIntegrable_const.add hu2)
      intro t _
      nlinarith [sq_nonneg (x - u t)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hu2, intervalIntegral.integral_const,
      smul_eq_mul] at h1
    nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- `‖F(t) - F(s)‖ ≤ √((t - s) M)` for `s ≤ t` in `[-R, R]`, when `F' = dF/dt` is continuous on
`[-R, R]` and `∫_{-R}^{R} ‖F'‖² ≤ M` (fundamental theorem of calculus and Cauchy–Schwarz). -/
lemma norm_sub_le_sqrt {R : ℝ} {F F' : ℝ → ℂ} (hFd : ∀ t ∈ Icc (-R) R, HasDerivAt F (F' t) t)
    (hF'c : ContinuousOn F' (Icc (-R) R)) {M : ℝ}
    (hFM : (∫ t in (-R)..R, ‖F' t‖ ^ (2 : ℕ)) ≤ M) {s t : ℝ} (hs : s ∈ Icc (-R) R)
    (ht : t ∈ Icc (-R) R) (hst : s ≤ t) :
    ‖F t - F s‖ ≤ Real.sqrt ((t - s) * M) := by
  have hsub : Icc s t ⊆ Icc (-R) R := Icc_subset_Icc hs.1 ht.2
  have hcont : ContinuousOn F' (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact hF'c.mono hsub
  have hFTC : ∫ u in s..t, F' u = F t - F s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hFd u (hsub ?_))
      hcont.intervalIntegrable
    rwa [uIcc_of_le hst] at hu
  rw [← hFTC]
  have hn : ContinuousOn (fun u : ℝ => ‖F' u‖) (Icc s t) := (hF'c.mono hsub).norm
  have h1 := intervalIntegral.norm_integral_le_integral_norm (f := F') (μ := volume) hst
  have h2 := sq_intervalIntegral_le hst hn
  have hR : -R ≤ R := hs.1.trans hs.2
  have hRR : ContinuousOn (fun u : ℝ => ‖F' u‖ ^ 2) (uIcc (-R) R) := by
    rw [uIcc_of_le hR]
    exact hF'c.norm.pow 2
  have h3 : (∫ u in s..t, ‖F' u‖ ^ 2) ≤ ∫ u in (-R)..R, ‖F' u‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval hs.1 hst ht.2
    · exact Eventually.of_forall fun u : ℝ => by positivity
    · exact hRR.intervalIntegrable
  have h4 : (t - s) * (∫ u in s..t, ‖F' u‖ ^ 2) ≤ (t - s) * M :=
    mul_le_mul_of_nonneg_left (h3.trans hFM) (sub_nonneg.mpr hst)
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt (h2.trans h4)))

/-- `‖e^a - e^b‖ ≤ e^{3B} ‖a - b‖` for `‖a‖, ‖b‖ ≤ B`. -/
lemma norm_cexp_sub_cexp_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp (3 * B) * ‖a - b‖ := by
  have h1 : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    ring_nf
  have h2 : ‖Complex.exp (a - b) - 1‖ ≤ ‖a - b‖ * Real.exp ‖a - b‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (a - b) 1
    simpa using this
  have h3 : ‖Complex.exp b‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm b).trans hb)
  have h4 : ‖a - b‖ ≤ 2 * B := (norm_sub_le a b).trans (by linarith)
  have h5 : Real.exp ‖a - b‖ ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr h4
  rw [h1, norm_mul]
  calc ‖Complex.exp b‖ * ‖Complex.exp (a - b) - 1‖
      ≤ Real.exp B * (‖a - b‖ * Real.exp (2 * B)) := by
        refine mul_le_mul h3 (h2.trans ?_) (norm_nonneg _) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
    _ = Real.exp (3 * B) * ‖a - b‖ := by
        rw [show 3 * B = B + 2 * B by ring, Real.exp_add]
        ring

end DistTools

/-- **Round 3b, `DistTools.lean`.** Riemann sums converge to the integral for every function
continuous on `[-R, R]`, and for `h e^F` uniformly over the paths `F` with `F(0) = 0` and
`∫_{-R}^{R} |F'|² ≤ M`, which satisfy `|F| ≤ √(2RM)` on `[-R, R]`. -/
theorem riemannSumConv : RiemannSumConv := by
  constructor
  · intro R f hR hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    obtain ⟨δ, hδ, hδf⟩ := huc (ε / (4 * R)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / δ)
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hNpos, hstep⟩ := step_lt hR hδ hN₀ hN
    rw [dist_comm, dist_eq_norm]
    have key := norm_integral_sub_riemannSum_le hR hNpos hf (η := ε / (4 * R))
      (fun s hs t ht hst => by
        have := hδf t ht s hs (by rw [Real.dist_eq]; linarith)
        rw [dist_eq_norm] at this
        exact this.le)
    calc _ ≤ 2 * R * (ε / (4 * R)) := key
      _ < ε := by
        rw [show 2 * R * (ε / (4 * R)) = ε / 2 by field_simp; ring]
        linarith
  · intro R h hR hh M ε hε
    obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    set M' : ℝ := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    set B : ℝ := Real.sqrt (2 * R * M') with hB
    set C : ℝ := Real.exp (3 * B) with hC
    have hC0 : 0 < C := Real.exp_pos _
    have hH' : 0 < |H| + 1 := by positivity
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hh)
    obtain ⟨δ₁, hδ₁, hδ₁h⟩ := huc (ε / (4 * R * C)) (by positivity)
    set δ₂ : ℝ := (ε / (4 * R * C * (|H| + 1))) ^ 2 / (M' + 1) with hδ₂
    have hδ₂0 : 0 < δ₂ := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / min δ₁ δ₂)
    refine ⟨N₀, fun N hN F F' hF0 hFd hF'c hFM => ?_⟩
    obtain ⟨hNpos, hstep⟩ := step_lt hR (lt_min hδ₁ hδ₂0) hN₀ hN
    have hint0 : 0 ≤ ∫ t in (-R)..R, ‖F' t‖ ^ (2 : ℕ) :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
    have hM0 : 0 ≤ M := hint0.trans hFM
    have hMM' : M' = M := max_eq_left hM0
    have hdiff : ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
        ‖F t - F s‖ ≤ Real.sqrt (|t - s| * M) := by
      intro s hs t ht
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        exact norm_sub_le_sqrt hFd hF'c hFM hs ht hst
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts), norm_sub_rev]
        exact norm_sub_le_sqrt hFd hF'c hFM ht hs hts
    have hbound : ∀ t ∈ Icc (-R) R, ‖F t‖ ≤ Real.sqrt (2 * R * M) := by
      intro t ht
      have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
      have := hdiff 0 h0 t ht
      rw [hF0, sub_zero, sub_zero] at this
      refine this.trans (Real.sqrt_le_sqrt ?_)
      have : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
      nlinarith [abs_nonneg t]
    refine ⟨?_, hbound⟩
    have hFB : ∀ t ∈ Icc (-R) R, ‖F t‖ ≤ B := by
      intro t ht
      rw [hB, hMM']
      exact hbound t ht
    have hFc : ContinuousOn F (Icc (-R) R) :=
      fun t ht => (hFd t ht).continuousAt.continuousWithinAt
    have hgc : ContinuousOn (fun t : ℝ => h t * Complex.exp (F t)) (Icc (-R) R) :=
      hh.mul hFc.cexp
    have key := norm_integral_sub_riemannSum_le hR hNpos hgc (η := ε / (2 * R)) ?_
    · calc _ ≤ 2 * R * (ε / (2 * R)) := key
        _ = ε := by field_simp
    intro s hs t ht hst
    have hst' : |t - s| < min δ₁ δ₂ := hst.trans_lt hstep
    have e1 : ‖h t - h s‖ < ε / (4 * R * C) := by
      have := hδ₁h t ht s hs (by rw [Real.dist_eq]; exact hst'.trans_le (min_le_left _ _))
      rwa [dist_eq_norm] at this
    have e2 : ‖Complex.exp (F t)‖ ≤ C := by
      rw [Complex.norm_exp, hC]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((hFB t ht).trans ?_))
      have : 0 ≤ B := Real.sqrt_nonneg _
      linarith
    have e3 : ‖h s‖ ≤ |H| + 1 := (hH s hs).trans (by linarith [le_abs_self H])
    have e4 : ‖Complex.exp (F t) - Complex.exp (F s)‖ ≤ C * ‖F t - F s‖ :=
      norm_cexp_sub_cexp_le (hFB t ht) (hFB s hs)
    have e5 : ‖F t - F s‖ ≤ ε / (4 * R * C * (|H| + 1)) := by
      refine (hdiff s hs t ht).trans ?_
      have h6 : |t - s| * M ≤ δ₂ * (M' + 1) := by
        refine mul_le_mul (hst'.le.trans (min_le_right _ _)) (by linarith) hM0 hδ₂0.le
      calc Real.sqrt (|t - s| * M) ≤ Real.sqrt (δ₂ * (M' + 1)) := Real.sqrt_le_sqrt h6
        _ = ε / (4 * R * C * (|H| + 1)) := by
          rw [hδ₂, div_mul_cancel₀ _ (by positivity), Real.sqrt_sq (by positivity)]
    calc ‖h t * Complex.exp (F t) - h s * Complex.exp (F s)‖
        = ‖(h t - h s) * Complex.exp (F t) +
            h s * (Complex.exp (F t) - Complex.exp (F s))‖ := by ring_nf
      _ ≤ ‖h t - h s‖ * ‖Complex.exp (F t)‖ +
            ‖h s‖ * ‖Complex.exp (F t) - Complex.exp (F s)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (ε / (4 * R * C)) * C + (|H| + 1) * (C * (ε / (4 * R * C * (|H| + 1)))) := by
          refine add_le_add (mul_le_mul e1.le e2 (norm_nonneg _) (by positivity))
            (mul_le_mul e3 (e4.trans (mul_le_mul_of_nonneg_left e5 hC0.le)) (norm_nonneg _)
              (by positivity))
      _ = ε / (2 * R) := by
          field_simp
          ring

/-! ## The pairing formula for complex functions -/

/-- **Round 3b, `DistTools.lean`.** `LapPairFunction` for complex-valued `Z`: the proof of
`lapPairFunction` (`LaplaceFunction.lean`) with `Z` complex. -/
theorem lapPairFunctionC : LapPairFunctionC := by
  intro Z hZ hf φ hφ
  have hLc : Continuous (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I)) := by
    simpa using LaplaceFunction.continuous_testLaplace_line hφ.1.continuous hφ.2 1
  obtain ⟨C, hC⟩ := LaplaceFunction.exists_bound_line_one testLaplaceDecay hφ
  have hLi : Integrable (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I)) volume :=
    (integrable_inv_one_add_sq.const_mul C).mono' hLc.aestronglyMeasurable
      (Eventually.of_forall hC)
  set K : ℝ → ℝ → ℂ := fun (t : ℝ) (u : ℝ) =>
    Complex.exp (-((1 + (t : ℂ) * I) * (u : ℂ))) * Z u *
      testLaplace φ (1 + (t : ℂ) * I) with hKdef
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hprod := hLi.norm.mul_prod hf.norm
    refine hprod.mono' ?_ (Eventually.of_forall fun ((t, u) : ℝ × ℝ) => le_of_eq ?_)
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          Complex.exp (-((1 + (p.1 : ℂ) * I) * (p.2 : ℂ)))) (volume.prod volume) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-((1 + (p.1 : ℂ) * I) * (p.2 : ℂ)))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => Z p.2) (volume.prod volume) :=
        hZ.comp_snd
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => testLaplace φ (1 + (p.1 : ℂ) * I))
          (volume.prod volume) :=
        hLc.aestronglyMeasurable.comp_fst
      exact (h1.mul h2).mul h3
    · simp only [hKdef, Function.uncurry_apply_pair, norm_mul, Complex.norm_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hre : (-((1 + (t : ℂ) * I) * (u : ℂ))).re = -u := by simp
      rw [hre]
      ring
  have hinner : ∀ u : ℝ, ∫ t : ℝ, K t u =
      ((Real.exp (-u) : ℝ) : ℂ) * Z u * ((2 * π : ℂ) * LaplaceFunction.expMul φ u) := by
    intro u
    rw [← LaplaceFunction.integral_exp_mul_testLaplace hφ hLi u, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
    simp only [hKdef]
    rw [show -((1 + (t : ℂ) * I) * (u : ℂ)) = -(u : ℂ) + -((t : ℂ) * (u : ℂ) * I) by ring,
      Complex.exp_add]
    push_cast
    ring
  unfold lapPair
  simp only [Complex.ofReal_one]
  calc (∫ v : ℝ, Z v * (φ v : ℂ)) = (1 / (2 * π : ℂ)) * ∫ u : ℝ, ∫ t : ℝ, K t u := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
        dsimp only
        rw [hinner u]
        have hexp : ((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          simp
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        simp only [LaplaceFunction.expMul, Complex.ofReal_mul]
        field_simp
        linear_combination (-(Z u * (φ u : ℂ))) * hexp
    _ = (1 / (2 * π : ℂ)) * ∫ t : ℝ, ∫ u : ℝ, K t u := by
        rw [integral_integral_swap hK]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
        simp only [hKdef]
        rw [integral_mul_const]

/-- All seven block-G targets of round 3b. -/
theorem DistTools.blockG :
    TendstoInDistLawCongr ∧ AuxProbBridge ∧ SlutskyVarying ∧ ApproxDist ∧ CramerWoldVarying ∧
      RiemannSumConv ∧ LapPairFunctionC :=
  ⟨tendstoInDistLawCongr, auxProbBridge, slutskyVarying, approxDist, cramerWoldVarying,
    riemannSumConv, lapPairFunctionC⟩

end

end LocalSigns
