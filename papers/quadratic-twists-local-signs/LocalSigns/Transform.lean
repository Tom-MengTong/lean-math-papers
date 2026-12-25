import LocalSigns.Interfaces3b

/-!
# Round 3b of stage 3, block H: (5.9), truncation, prime powers

Proofs of the four block-H targets of `Interfaces3b.lean` for the paper, in this order:

* `mellinContEq : MellinContEq`. For `Re s > 0` a kernel combination `K` is locally integrable
  on `(0, ∞)`, bounded near `0` (from `K - K₀ = O(y^ε)`), and `O(y^{-(Re s + 1)})` at `∞` (the
  decay of `AnalyticHyp.atTop`, of every order), so its Mellin integral converges
  (`mellinConvergent_of_isBigO_rpow` with `a = Re s + 1`, `b = 0`); this covers `Re s ≥ 1`,
  where `MellinOK` of `MellinOrder.lean` does not apply. Then
  `𝓜(K - K₀ 1_{(0,1]})(s) = 𝓜K(s) - K₀/s` (`hasMellin_sub`, `hasMellin_one_Ioc`).
* `bilateralTransform : BilateralTransform`. Measurability: a combination is continuous on
  `(0, ∞)` off the countable union of the jump sets (`countable_of_pwc`), so its extension by
  `0` off `(0, ∞)` is measurable (`measurable_indicator_of_continuousOn`, through preimages of
  open sets), whatever the kernels do on `(-∞, 0]`; the arguments `n e^{-vT}` are positive
  (`measurable_comb_comp`). The transform: the substitution `y = n e^{-vT}` on all of `ℝ`
  (`integral_image_eq_integral_abs_deriv_smul` and `integrableOn_image_iff_...`) gives
  `∫ e^{-zv} K(n e^{-vT}) dv = T^{-1} n^{-z/T} 𝓜K(z/T)`, with integrability equivalent to
  `MellinConvergent K (z/T)` (`subst`). Then `T^{1+q} T^{-1} = (1/T)^{-q}`,
  `n^{-1/2} n^{-s} = n^{-(1/2+s)}`, and `mellinContEq` at `s = z/T`.
* `truncationError : TruncationError`. `|λ_j(n)|, |ρ(n)| ≤ d_{H+1}(n) ≤ n^{H+1}`
  (`divisorFn_le_pow`), and `|K(y)| ≤ C_M y^{-M}` for `y ≥ y₀` (`comb_bound`).
  - Summability: comparison with `(n+1)^{-2}`, for `M = H + 3` (`summable_uTerm`).
  - Measurability of `localZ`: the partial sums are measurable and converge at every `v`
    (`measurable_of_tendsto_metrizable`).
  - The uniform bound. With `L = log X`, `ℓ = log L`, `T ≤ L/ℓ²` and `log Y ≥ L/√ℓ - log 2`,
    eventually `e^{2dT} ≤ Y` and `L^k ≤ Y` (`cutoff_large`, from `e^ℓ ≥ ℓ³/6`). For `v ≤ d`
    and `n > Y` this gives `n e^{-vT} ≥ √Y ≥ y₀`, and the tail of the series is at most
    `C_M e^{MvT} Y^{-(M-H-3)} ζ(2)` (`tail_norm_le`). With `M = 2(2H + 7)`,
    `|T^{1+q}| ≤ L^{(1+q)₊} ≤ Y` and `|B_ρ(1/T)| ≤ Y^{H+2}` (`norm_dirPoly_rho_le`), the
    difference is at most `C_M ζ(2)/Y`, uniformly in `D` and `v ≤ d`.
* `primePowerTerms : PrimePowerTerms`, with `a = 1/T`, `Y = cutoffY X`, `Y' = ⌊√Y⌋`, `z = 1+it`.
  For `Y ≥ 2` the sum splits into the terms `ℓ = 2`, over the primes `p ≤ Y'`, and the terms
  `ℓ ≥ 3` (`primePowerSum_eq`).
  - `ℓ ≥ 3`: `|p^{-ℓaz} - p^{-ℓa}| ≤ ℓ a |t| log p` (`norm_cpow_sub_le`) and
    `∑_{ℓ ≥ 3} p^{-ℓ/2} ≤ 4 p^{-3/2}` (`geom_sqrt_le`), so these terms are at most
    `12 log 4 · H a |t|` (`norm_S3_le`, by `sum_log_div_le` with `σ = 1/2`), deterministically.
  - `ℓ = 2`: the summand is `χ_D(p)² g_p(z)` with `g_p(z) = b(p,2)/2 · (p^{-1-2az} - p^{-1-2a})`
    (`ppTerm_two`). As `χ_D(p)² = 1` unless `p ∣ D` (`kronecker_prime_sq`), replacing
    `χ_D(p)²` by `1` costs at most `E(D) = H a |R| ∑_{p ≤ Y', p ∣ D} log p / p`, uniformly on
    `|t| ≤ R` (`norm_S2_sub_le`). By the fifth field of `IsAuxMeasure`,
    `∑_D w(D) E(D) ≤ H a |R| (2 log 4 + |C₀| log 4 · L X^{-9/10} Y')` (`expect_div_le`), which
    tends to `0` (`lam_sqrt_tendsto`); Markov's inequality (`markov_sum`) bounds the weight of
    `{E > ε/3}`, which contains every `D` for which the conclusion fails.
  - The deterministic sum `∑_{p ≤ Y'} g_p(z)` is half the difference of the truncated `orth₃`
    series at `2az` and at `2a`. `NoiseCov.single_lim` (the tail beyond `Y'`, using
    `Y'^{-2a}/a → 0` from `cutoff_asymp`, `sqrt_cutoff_tendsto`; continuity at `0` of the
    holomorphic remainder) and `log(1/(2az)) - log(1/(2a)) = -log z` (`S2_identity`) give
    `|∑_{p ≤ Y'} g_p(z) + (κ/2) log z| < ε/3` uniformly on `|t| ≤ R`.

Helper declarations are in the namespace `LocalSigns.Transform`. Every bound variable in a
statement has an explicit type.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace Transform

open MellinOrder

variable {m : ℕ}

/-! ## Kernel combinations on `(0, ∞)` -/

lemma comb_integrableOn_Icc {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) {a b : ℝ} (ha : 0 < a) : IntegrableOn (W.comb j c) (Icc a b) := by
  unfold KernelData.comb
  exact integrable_finsetSum _ fun l _ =>
    (integrableOn_Icc_of_pwc (hW.locBdd j l) (hW.pwc j l) ha).const_mul (c l)

lemma comb_locInt {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m) (c : Fin (W.r j) → ℝ) :
    LocallyIntegrableOn (fun y : ℝ => (W.comb j c y : ℂ)) (Ioi 0) :=
  locInt_of_icc fun _ _ ha => (comb_integrableOn_Icc hW j c ha).ofReal

/-- The decay of `AnalyticHyp.atTop`, of every order, for a combination. -/
lemma comb_isBigO_atTop {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (B : ℝ) (hB : 0 < B) : W.comb j c =O[atTop] fun y : ℝ => y ^ (-B) := by
  unfold KernelData.comb
  exact IsBigO.fun_sum fun l _ => (hW.atTop j l B hB).const_mul_left (c l)

/-- A combination is bounded near `0` (from `K - K₀ = O(y^ε)`). -/
lemma comb_isBigO_zero {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) : W.comb j c =O[𝓝[>] 0] fun _ : ℝ => (1 : ℝ) := by
  unfold KernelData.comb
  refine IsBigO.fun_sum fun l _ => ?_
  refine IsBigO.const_mul_left ?_ (c l)
  obtain ⟨ε, hε, hO⟩ := hW.atZero j l
  have h1 : (fun y : ℝ => y ^ ε) =O[𝓝[>] 0] fun _ : ℝ => (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _), norm_one, one_mul]
    exact Real.rpow_le_one hy.1.le hy.2.le hε.le
  have h2 := (hO.trans h1).add (isBigO_const_const (W.K0 j l) one_ne_zero (𝓝[>] (0 : ℝ)))
  refine h2.congr_left fun y => ?_
  ring

/-- The Mellin transform of a combination converges on the whole half-plane `Re s > 0`. -/
lemma comb_mellinConvergent {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun y : ℝ => (W.comb j c y : ℂ)) s := by
  refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0) (comb_locInt hW j c) ?_
    (by linarith) ?_ hs
  · exact Complex.isBigO_ofReal_left.mpr (comb_isBigO_atTop hW j c _ (by linarith))
  · refine Complex.isBigO_ofReal_left.mpr ((comb_isBigO_zero hW j c).congr_right fun y => ?_)
    simp

/-! ## The substitution `y = n e^{-vT}` -/

lemma ofReal_exp_cpow (r : ℝ) (s : ℂ) : ((Real.exp r : ℝ) : ℂ) ^ s = Complex.exp (r * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos r).ne'),
    ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]

/-- (5.9) for one summand: `∫ e^{-zv} f(n e^{-vT}) dv = T⁻¹ n^{-z/T} 𝓜f(z/T)`, and the
integrand is integrable iff the Mellin transform converges at `z/T`. -/
lemma subst (f : ℝ → ℂ) {n T : ℝ} (hn : 0 < n) (hT : 0 < T) (z : ℂ) :
    (Integrable (fun v : ℝ => Complex.exp (-(z * v)) * f (n * Real.exp (-(v * T)))) ↔
      MellinConvergent f (z / T)) ∧
    ∫ v : ℝ, Complex.exp (-(z * v)) * f (n * Real.exp (-(v * T))) =
      (T : ℂ)⁻¹ * (n : ℂ) ^ (-(z / T)) * mellin f (z / T) := by
  set φ : ℝ → ℝ := fun v => n * Real.exp (-(v * T)) with hφ
  set φ' : ℝ → ℝ := fun v => n * (Real.exp (-(v * T)) * (-T)) with hφ'
  have hderiv : ∀ x ∈ univ, HasDerivWithinAt φ (φ' x) univ x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * T)) (-T) x := (hasDerivAt_mul_const T).neg
    exact ((h1.exp).const_mul n).hasDerivWithinAt
  have hinj : InjOn φ univ := by
    intro x _ y _ hxy
    have h1 : Real.exp (-(x * T)) = Real.exp (-(y * T)) := by
      simp only [hφ] at hxy
      exact mul_left_cancel₀ hn.ne' hxy
    have h2 := Real.exp_injective h1
    have : x * T = y * T := by linarith
    exact mul_right_cancel₀ hT.ne' this
  have himage : φ '' univ = Ioi 0 := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨x, rfl⟩
      exact mul_pos hn (Real.exp_pos _)
    · intro hy
      refine ⟨-(Real.log (y / n)) / T, ?_⟩
      simp only [hφ]
      rw [show -(-(Real.log (y / n)) / T * T) = Real.log (y / n) by field_simp,
        Real.exp_log (div_pos hy hn)]
      field_simp
  set s : ℂ := z / T with hs
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hns : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
  have key : ∀ v : ℝ, |φ' v| • (((φ v : ℝ) : ℂ) ^ (s - 1) • f (φ v)) =
      ((T : ℂ) * (n : ℂ) ^ s) * (Complex.exp (-(z * v)) * f (n * Real.exp (-(v * T)))) := by
    intro v
    have habs : |φ' v| = T * φ v := by
      simp only [hφ', hφ]
      rw [show n * (Real.exp (-(v * T)) * -T) = -(T * (n * Real.exp (-(v * T)))) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hφ0 : ((φ v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hn (Real.exp_pos _)).ne'
    have hpow : ((φ v : ℝ) : ℂ) ^ s = (n : ℂ) ^ s * Complex.exp (-(z * v)) := by
      simp only [hφ]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn.le (Real.exp_pos _).le,
        ofReal_exp_cpow]
      congr 2
      rw [hs]; push_cast; field_simp
    rw [habs, Complex.cpow_sub _ _ hφ0, Complex.cpow_one, smul_eq_mul, Complex.real_smul, hpow]
    simp only [hφ]
    push_cast
    field_simp
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj
    (fun y : ℝ => (y : ℂ) ^ (s - 1) • f y)
  have heq := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
    (fun y : ℝ => (y : ℂ) ^ (s - 1) • f y)
  rw [himage] at hint heq
  simp only [key, integrableOn_univ, Measure.restrict_univ] at hint heq
  have hc : IsUnit ((T : ℂ) * (n : ℂ) ^ s) := (mul_ne_zero hT0 hns).isUnit
  constructor
  · rw [MellinConvergent, hint, integrable_const_mul_iff hc]
  · rw [integral_const_mul] at heq
    rw [mellin, heq, Complex.cpow_neg]
    generalize (∫ v : ℝ, Complex.exp (-(z * v)) * f (n * Real.exp (-(v * T)))) = I
    field_simp

/-! ## Measurability through the restriction to `(0, ∞)` -/

/-- The trace on `S` of the preimage of an open set under a function continuous on `S \ E`,
`E` countable, is measurable. -/
lemma measurableSet_preimage_inter {f : ℝ → ℝ} {S E : Set ℝ} (hS : MeasurableSet S)
    (hE : E.Countable) (hf : ContinuousOn f (S \ E)) {U : Set ℝ} (hU : IsOpen U) :
    MeasurableSet (f ⁻¹' U ∩ S) := by
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hf U hU
  have h : f ⁻¹' U ∩ S = (V ∩ (S \ E)) ∪ (f ⁻¹' U ∩ S ∩ E) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y ∈ E
      · exact Or.inr ⟨⟨h1, h2⟩, hy⟩
      · left
        rw [← hVeq]
        exact ⟨h1, h2, hy⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h, _⟩)
      · have h4 : y ∈ V ∩ (S \ E) := ⟨h1, h2, h3⟩
        rw [← hVeq] at h4
        exact ⟨h4.1, h2⟩
      · exact h
  rw [h]
  exact (hV.measurableSet.inter (hS.diff hE.measurableSet)).union
    (hE.mono inter_subset_right).measurableSet

/-- A function continuous on `S \ E`, `E` countable, is measurable after restriction to `S`
(extension by `0`), whatever its values off `S`. -/
lemma measurable_indicator_of_continuousOn {f : ℝ → ℝ} {S E : Set ℝ} (hS : MeasurableSet S)
    (hE : E.Countable) (hf : ContinuousOn f (S \ E)) : Measurable (S.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  rw [Set.indicator_preimage]
  exact (measurableSet_preimage_inter hS hE hf hU).union
    ((measurable_zero hU.measurableSet).diff hS)

/-- A kernel combination is continuous on `(0, ∞)` off a countable set. -/
lemma comb_continuousOn {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) : ∃ E : Set ℝ, E.Countable ∧ ContinuousOn (W.comb j c) (Ioi 0 \ E) := by
  choose E hE hfin hcont _ using fun l : Fin (W.r j) => hW.pwc j l
  refine ⟨⋃ l, E l, countable_iUnion fun l => countable_of_pwc (hE l) (hfin l), ?_⟩
  unfold KernelData.comb
  refine continuousOn_finsetSum _ fun l _ => ?_
  exact continuousOn_const.mul ((hcont l).mono (sdiff_subset_sdiff_right (subset_iUnion E l)))

/-- A kernel combination restricted to `(0, ∞)` is measurable. -/
lemma comb_indicator_measurable {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) : Measurable ((Ioi (0 : ℝ)).indicator (W.comb j c)) := by
  obtain ⟨E, hE, hc⟩ := comb_continuousOn hW j c
  exact measurable_indicator_of_continuousOn measurableSet_Ioi hE hc

/-- `v ↦ K(n e^{-vT})` is measurable for `n > 0`. -/
lemma measurable_comb_comp {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) {n : ℝ} (hn : 0 < n) (T : ℝ) :
    Measurable fun v : ℝ => (W.comb j c (n * Real.exp (-(v * T))) : ℂ) := by
  have h : (fun v : ℝ => W.comb j c (n * Real.exp (-(v * T)))) =
      fun v : ℝ => (Ioi (0 : ℝ)).indicator (W.comb j c) (n * Real.exp (-(v * T))) := by
    funext v
    rw [indicator_of_mem (show n * Real.exp (-(v * T)) ∈ Ioi (0 : ℝ) from
      mul_pos hn (Real.exp_pos _))]
  have h2 : Measurable fun v : ℝ => W.comb j c (n * Real.exp (-(v * T))) := by
    rw [h]
    exact (comb_indicator_measurable hW j c).comp (by fun_prop)
  exact Complex.measurable_ofReal.comp h2

end Transform

open Transform in
/-- **The continued Mellin transform on `Re s > 0`.** -/
theorem mellinContEq : MellinContEq := by
  intro m W hW j c s hs
  have hconv := comb_mellinConvergent hW j c hs
  refine ⟨hconv, ?_⟩
  have hind := hasMellin_one_Ioc hs
  have hg : MellinConvergent (fun t : ℝ => (W.comb0 j c : ℂ) •
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t) s := hind.1.const_smul _
  have hsub := hasMellin_sub hconv hg
  rw [KernelData.mellinCont]
  have hfun : (fun y : ℝ => ((W.comb j c y - W.comb0 j c * (Ioc (0 : ℝ) 1).indicator 1 y : ℝ) : ℂ))
      = fun t => (W.comb j c t : ℂ) - (W.comb0 j c : ℂ) •
          (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t := by
    funext y
    by_cases hy : y ∈ Ioc (0 : ℝ) 1 <;> simp [hy]
  rw [hfun, hsub.2, mellin_const_smul, hind.2, smul_eq_mul]
  ring

namespace Transform

/-- `T^{1+q} T^{-1} = (1/T)^{-q}`. -/
lemma zpow_mul_inv {T : ℝ} (hT : 0 < T) (q : ℤ) :
    ((T ^ (1 + q) : ℝ) : ℂ) * (T : ℂ)⁻¹ = ((1 / T : ℝ) : ℂ) ^ (-q) := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  rw [zpow_add₀ hT0, zpow_one, one_div, inv_zpow', neg_neg]
  field_simp

/-- `n^{-1/2} n^{-s} = n^{-(1/2+s)}`. -/
lemma sqrt_inv_mul_cpow {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ) ^ (-s) = 1 / (n : ℂ) ^ ((1 / 2 : ℂ) + s) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  rw [Complex.ofReal_natCast, hsq, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
  field_simp

end Transform

open Transform in
/-- **(5.9)**, the bilateral transform of the truncated coordinate. -/
theorem bilateralTransform : BilateralTransform := by
  intro m A W hW j c q ρ Y T D hT
  set C₁ : ℂ := ((T ^ (1 + q) : ℝ) : ℂ) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ) with hC₁
  set a : ℕ → ℂ := fun n : ℕ => A.lam j n * ((kronecker D n : ℤ) : ℂ) /
    (Real.sqrt (n : ℝ) : ℂ) with ha
  have hpos : ∀ n ∈ Finset.Icc 1 Y, (0 : ℝ) < n := fun n hn => by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast this
  have hZ : ∀ v : ℝ, localZTrunc A W j c q ρ Y T D v =
      ∑ n ∈ Finset.Icc 1 Y, C₁ * a n * (W.comb j c ((n : ℝ) * Real.exp (-(v * T))) : ℂ) := by
    intro v
    simp only [localZTrunc, combSumTrunc, Finset.mul_sum, hC₁, ha]
    exact Finset.sum_congr rfl fun n _ => by ring
  refine ⟨?_, fun z hz => ?_⟩
  · rw [show localZTrunc A W j c q ρ Y T D = fun v : ℝ => ∑ n ∈ Finset.Icc 1 Y,
        C₁ * a n * (W.comb j c ((n : ℝ) * Real.exp (-(v * T))) : ℂ) from funext hZ]
    exact Finset.measurable_fun_sum _ fun n hn =>
      measurable_const.mul (measurable_comb_comp hW j c (hpos n hn) T)
  · have hfun : (fun v : ℝ => Complex.exp (-(z * (v : ℂ))) * localZTrunc A W j c q ρ Y T D v) =
        fun v : ℝ => ∑ n ∈ Finset.Icc 1 Y, C₁ * a n * (Complex.exp (-(z * (v : ℂ))) *
          (W.comb j c ((n : ℝ) * Real.exp (-(v * T))) : ℂ)) := by
      funext v
      rw [hZ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hs : 0 < (z / T).re := by
      rw [Complex.div_ofReal_re]
      exact div_pos hz hT
    have hconv := mellinContEq m W hW j c (z / T) hs
    have hsub := fun (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) =>
      subst (fun y : ℝ => (W.comb j c y : ℂ)) (hpos n hn) hT z
    rw [hfun]
    refine ⟨integrable_finsetSum _ fun n hn => ((hsub n hn).1.2 hconv.1).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun n hn => ((hsub n hn).1.2 hconv.1).const_mul _]
    have hzT : ((1 / T : ℝ) : ℂ) * z = z / T := by
      push_cast
      ring
    rw [hzT, hconv.2, dirPoly, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, (hsub n hn).2, ← zpow_mul_inv hT q]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have key := sqrt_inv_mul_cpow hn1 (z / T)
    simp only [hC₁, ha]
    rw [div_eq_mul_inv (A.lam j n * _), div_eq_mul_inv (A.lam j n * _)]
    rw [one_div] at key
    rw [← key]
    ring

namespace Transform

variable {m : ℕ}

/-! ## Asymptotics of the cutoff -/

/-- For large `X` and `0 ≤ T ≤ L/(log L)²`: `e^{2dT} ≤ Y` and `L^k ≤ Y`, with `L = log X`,
`Y = cutoffY X`. -/
lemma cutoff_large (d : ℝ) (k : ℕ) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    0 < Real.log X ∧ 1 ≤ Real.log (Real.log X) ∧ ∀ T : ℝ, 0 ≤ T →
      T ≤ Real.log X / Real.log (Real.log X) ^ (2 : ℕ) →
      Real.exp (d * T) ^ (2 : ℕ) ≤ cutoffY X ∧ Real.log X ^ k ≤ cutoffY X := by
  set ℓ₀ : ℝ := max (max 4 (4 * |d|)) (6 * ((k : ℝ) + 1)) with hℓ₀
  refine ⟨Real.exp (Real.exp ℓ₀), fun X hX => ?_⟩
  have hLe : Real.exp ℓ₀ ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp ℓ₀)]
    exact Real.log_le_log (Real.exp_pos _) hX
  set L := Real.log X with hL
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hℓ0 : ℓ₀ ≤ Real.log L := by
    rw [← Real.log_exp ℓ₀]
    exact Real.log_le_log (Real.exp_pos _) hLe
  set ℓ := Real.log L with hℓ
  have hℓ4 : 4 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ0
  have hℓd : 4 * |d| ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ0
  have hℓk : 6 * ((k : ℝ) + 1) ≤ ℓ := le_trans (le_max_right _ _) hℓ0
  have hLexp : Real.exp ℓ = L := Real.exp_log hLpos
  set s := Real.sqrt ℓ with hs
  have hss : s * s = ℓ := Real.mul_self_sqrt (by linarith)
  have hs2 : 2 ≤ s := by
    rw [hs, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hℓ4
  have hspos : 0 < s := by linarith
  have hL3 : ℓ ^ 3 / 6 ≤ L := by
    have := Real.pow_div_factorial_le_exp ℓ (by linarith) 3
    rw [hLexp] at this
    simpa [Nat.factorial] using this
  have hLℓ : ℓ ≤ L := by have := Real.add_one_le_exp ℓ; linarith
  set u := L / s with hu
  have hLu : L = u * s := by rw [hu]; field_simp
  have hu_s : s ≤ u := by
    rw [hu, le_div_iff₀ hspos]
    nlinarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E := Real.exp u with hE
  have hYdef : cutoffY X = ⌊E⌋₊ := rfl
  have hE2 : 2 ≤ E := by have := Real.add_one_le_exp u; linarith
  have hYge : E / 2 ≤ (cutoffY X : ℝ) := by
    have := Nat.lt_floor_add_one E
    rw [← hYdef] at this
    linarith
  have hkey : ∀ w : ℝ, w + Real.log 2 ≤ u → Real.exp w ≤ cutoffY X := by
    intro w hw
    calc Real.exp w ≤ Real.exp (u - Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = E / 2 := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
      _ ≤ _ := hYge
  refine ⟨hLpos, by linarith, fun T hT0 hTle => ⟨?_, ?_⟩⟩
  · rw [← Real.exp_nat_mul]
    apply hkey
    have h1 : d * T ≤ |d| * T := mul_le_mul_of_nonneg_right (le_abs_self d) hT0
    have h2 : |d| * T ≤ |d| * (L / ℓ ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hTle (abs_nonneg d)
    have h3 : L / ℓ ^ (2 : ℕ) = u / s ^ 3 := by
      rw [← hss, hLu]
      field_simp
    have h4 : 4 * |d| ≤ s ^ 3 := by
      have : s ^ 3 = s * (s * s) := by ring
      rw [this, hss]
      nlinarith
    have h5 : 2 * (|d| * (u / s ^ 3)) ≤ u / 2 := by
      have hs3 : 0 < s ^ 3 := by positivity
      rw [show 2 * (|d| * (u / s ^ 3)) = (4 * |d|) * u / (2 * s ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have hu0 : 0 ≤ u := by linarith
      nlinarith [abs_nonneg d]
    have h6 : Real.log 2 ≤ u / 2 := by linarith
    rw [h3] at h2
    push_cast
    linarith
  · have h7 : s ^ 5 / 6 ≤ u := by
      have h8 : s ^ 5 / 6 * s ≤ u * s := by
        rw [← hLu]
        calc s ^ 5 / 6 * s = (s * s) ^ 3 / 6 := by ring
          _ = ℓ ^ 3 / 6 := by rw [hss]
          _ ≤ L := hL3
      exact le_of_mul_le_mul_right h8 hspos
    have h9 : 6 * ((k : ℝ) + 1) * (s * s) ≤ s ^ 5 := by
      have : s ^ 5 = (s * s) * (s * (s * s)) := by ring
      rw [this, hss]
      have : 6 * ((k : ℝ) + 1) ≤ s * ℓ := by nlinarith
      nlinarith
    calc L ^ k = Real.exp ℓ ^ k := by rw [hLexp]
      _ = Real.exp (k * ℓ) := by rw [Real.exp_nat_mul]
      _ ≤ cutoffY X := by
          apply hkey
          rw [hss] at h9
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith

/-! ## The tail of `U_{j,K,χ}` -/

/-- `d_J(n) ≤ n^J` for `n ≥ 1`. -/
lemma divisorFn_le_pow (J : ℕ) : ∀ {n : ℕ}, 1 ≤ n → divisorFn J n ≤ n ^ J := by
  induction J with
  | zero =>
    intro n hn
    simp only [divisorFn, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | succ J ih =>
    intro n hn
    rw [divisorFn_succ]
    calc ∑ d ∈ n.divisors, divisorFn J d ≤ ∑ _d ∈ n.divisors, n ^ J := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
          exact (ih hd1).trans (Nat.pow_le_pow_left (Nat.divisor_le hd) J)
      _ = n.divisors.card * n ^ J := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n ^ J := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
      _ = n ^ (J + 1) := by ring

/-- `|λ_j(n)| ≤ n^{H+1}`. -/
lemma norm_lam_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {n : ℕ} (hn : 1 ≤ n) :
    ‖A.lam j n‖ ≤ (n : ℝ) ^ (A.H + 1) := by
  have h1 := toAF_lam_le A hA j n
  rw [toAF_apply _ (by omega)] at h1
  exact h1.trans (by exact_mod_cast divisorFn_le_pow (A.H + 1) hn)

/-- `|ρ(n)| ≤ n^{H+1}`. -/
lemma norm_rho_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {ρ : ℕ → ℂ}
    (hρ : IsDirichletInverse (A.lam j) ρ) {n : ℕ} (hn : 1 ≤ n) :
    ‖ρ n‖ ≤ (n : ℝ) ^ (A.H + 1) := by
  have h1 := toAF_rho_le A hA j ρ hρ n
  rw [toAF_apply _ (by omega)] at h1
  exact h1.trans (by exact_mod_cast divisorFn_le_pow (A.H + 1) hn)

/-- `|K(y)| ≤ C y^{-M}` for large `y`. -/
lemma comb_bound {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m) (c : Fin (W.r j) → ℝ)
    {M : ℕ} (hM : 0 < M) :
    ∃ C y₀ : ℝ, 0 < C ∧ 0 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y → |W.comb j c y| ≤ C * (y ^ M)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := (comb_isBigO_atTop hW j c (M : ℝ) (by exact_mod_cast hM)).exists_pos
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 hC.bound
  refine ⟨C, max y₁ 1, hC0, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have := hy₁ y (le_trans (le_max_left _ _) hy)
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), Real.rpow_neg hy0.le,
    Real.rpow_natCast] at this

/-- A summand of `U_{j,K,χ}(x)`. -/
def uTerm (A : ArithData m) (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ) (χ : ℕ → ℤ)
    (x : ℝ) (n : ℕ) : ℂ :=
  A.lam j n * (χ n : ℂ) / (Real.sqrt (n : ℝ) : ℂ) * (W.comb j c ((n : ℝ) * x) : ℂ)

/-- A summand of `U_{j,K,χ}(x)` at `n x ≥ y₀`. -/
lemma uTerm_bound {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (c : Fin (W.r j) → ℝ) {χ : ℕ → ℤ} (hχ : ∀ n : ℕ, |χ n| ≤ 1) {C y₀ : ℝ} {M : ℕ}
    (hC : ∀ y : ℝ, y₀ ≤ y → |W.comb j c y| ≤ C * (y ^ M)⁻¹) {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : 1 ≤ n) (hnx : y₀ ≤ n * x) :
    ‖uTerm A W j c χ x n‖ ≤ C * (x ^ M)⁻¹ * ((n : ℝ) ^ (A.H + 1) / (n : ℝ) ^ M) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold uTerm
  simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := norm_lam_le hA j hn
  have h2 : |(χ n : ℝ)| ≤ 1 := by exact_mod_cast hχ n
  have h3 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h4 := hC _ hnx
  have hC0 : 0 ≤ C * (((n : ℝ) * x) ^ M)⁻¹ := (abs_nonneg _).trans h4
  calc ‖A.lam j n‖ * |(χ n : ℝ)| / Real.sqrt n * |W.comb j c (n * x)|
      ≤ (n : ℝ) ^ (A.H + 1) * 1 / 1 * (C * (((n : ℝ) * x) ^ M)⁻¹) := by
        gcongr
    _ = C * (x ^ M)⁻¹ * ((n : ℝ) ^ (A.H + 1) / (n : ℝ) ^ M) := by
        rw [mul_pow]
        field_simp

/-- `U_{j,K,χ}(x)` converges absolutely for `x > 0`. -/
lemma summable_uTerm {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (hW : W.AnalyticHyp) (c : Fin (W.r j) → ℝ) {χ : ℕ → ℤ} (hχ : ∀ n : ℕ, |χ n| ≤ 1) {x : ℝ}
    (hx : 0 < x) : Summable (fun n : ℕ => uTerm A W j c χ x (n + 1)) := by
  obtain ⟨C, y₀, hC0, hy₀, hC⟩ := comb_bound hW j c (M := A.H + 3) (by omega)
  have hg : Summable (fun n : ℕ => C * (x ^ (A.H + 3))⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (y₀ / x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnx : y₀ ≤ ((n + 1 : ℕ) : ℝ) * x := by
    have : y₀ / x ≤ ((n + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast (show N ≤ n + 1 by omega))
    rwa [div_le_iff₀ hx] at this
  refine (uTerm_bound hA j c hχ hC hx (by omega) hnx).trans (le_of_eq ?_)
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  field_simp
  ring

lemma combSum_eq (A : ArithData m) (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (χ : ℕ → ℤ) (x : ℝ) : combSum A W j c χ x = ∑' n : ℕ, uTerm A W j c χ x (n + 1) := by
  unfold combSum uTerm
  congr 1
  funext n
  push_cast
  ring

/-- `U - U^{≤Y}` is the tail of the series. -/
lemma combSum_sub_trunc (A : ArithData m) (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (χ : ℕ → ℤ) (x : ℝ) (Y : ℕ) (hs : Summable (fun n : ℕ => uTerm A W j c χ x (n + 1))) :
    combSum A W j c χ x - combSumTrunc A W j c χ Y x = ∑' i : ℕ, uTerm A W j c χ x (i + Y + 1) := by
  rw [combSum_eq, ← hs.sum_add_tsum_nat_add Y]
  have : combSumTrunc A W j c χ Y x = ∑ i ∈ Finset.range Y, uTerm A W j c χ x (i + 1) := by
    unfold combSumTrunc
    rw [sum_Icc_eq_sum_range]
    rfl
  rw [this, add_sub_cancel_left]

/-- `∑_{i ≥ 0} (i+1)^{-2}`. -/
def zeta2 : ℝ := ∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ 2

lemma summable_zeta2 : Summable (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

lemma zeta2_nonneg : 0 ≤ zeta2 := tsum_nonneg fun i => by positivity

/-- The tail of `U_{j,K,χ}(x)` beyond `Y`. -/
lemma tail_norm_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (c : Fin (W.r j) → ℝ) {χ : ℕ → ℤ} (hχ : ∀ n : ℕ, |χ n| ≤ 1) {C y₀ : ℝ} {M : ℕ}
    (hM : A.H + 3 ≤ M) (hC0 : 0 ≤ C) (hC : ∀ y : ℝ, y₀ ≤ y → |W.comb j c y| ≤ C * (y ^ M)⁻¹)
    {x : ℝ} (hx : 0 < x) {Y : ℕ} (hY : 1 ≤ Y) (hYx : ∀ n : ℕ, Y + 1 ≤ n → y₀ ≤ n * x) :
    ‖∑' i : ℕ, uTerm A W j c χ x (i + Y + 1)‖ ≤
      C * (x ^ M)⁻¹ * ((Y : ℝ) ^ (M - (A.H + 3)))⁻¹ * zeta2 := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  refine tsum_of_norm_bounded (summable_zeta2.hasSum.mul_left (C * (x ^ M)⁻¹ *
    ((Y : ℝ) ^ (M - (A.H + 3)))⁻¹)) fun i => ?_
  have hn1 : 1 ≤ i + Y + 1 := by omega
  refine (uTerm_bound hA j c hχ hC hx hn1 (hYx _ (by omega))).trans ?_
  rw [mul_assoc (C * (x ^ M)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set n : ℕ := i + Y + 1 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hin : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
  have hYn : (Y : ℝ) ≤ n := by exact_mod_cast (show Y ≤ n by omega)
  set k := M - (A.H + 3) with hk
  have hM' : M = (A.H + 1) + (2 + k) := by omega
  have hpow : (n : ℝ) ^ M = (n : ℝ) ^ (A.H + 1) * ((n : ℝ) ^ 2 * (n : ℝ) ^ k) := by
    rw [hM']
    ring
  rw [hpow]
  have hA0 : (0 : ℝ) < (n : ℝ) ^ (A.H + 1) := by positivity
  calc (n : ℝ) ^ (A.H + 1) / ((n : ℝ) ^ (A.H + 1) * ((n : ℝ) ^ 2 * (n : ℝ) ^ k))
      = 1 / ((n : ℝ) ^ 2 * (n : ℝ) ^ k) := by field_simp
    _ ≤ 1 / (((i + 1 : ℕ) : ℝ) ^ 2 * (Y : ℝ) ^ k) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
    _ = ((Y : ℝ) ^ k)⁻¹ * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) := by field_simp

/-- `|B_ρ(a)| ≤ Y^{H+2}` for `a ≥ 0`. -/
lemma norm_dirPoly_rho_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {ρ : ℕ → ℂ}
    (hρ : IsDirichletInverse (A.lam j) ρ) (Y : ℕ) (D : ℤ) {a : ℝ} (ha : 0 ≤ a) :
    ‖dirPoly Y ρ D (a : ℂ)‖ ≤ (Y : ℝ) ^ (A.H + 2) := by
  unfold dirPoly
  calc ‖∑ n ∈ Finset.Icc 1 Y, ρ n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 Y, ‖ρ n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 Y, (Y : ℝ) ^ (A.H + 1) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.1 hn
        rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn1]
        have h1 := norm_rho_le hA j hρ hn1
        have h2 := kronecker_norm_le_one D n
        have h3 : 1 ≤ (n : ℝ) ^ ((1 / 2 : ℂ) + (a : ℂ)).re :=
          Real.one_le_rpow (by exact_mod_cast hn1) (by simp; linarith)
        have h4 : (n : ℝ) ^ (A.H + 1) ≤ (Y : ℝ) ^ (A.H + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnY) _
        calc ‖ρ n‖ * ‖(kronecker D n : ℂ)‖ / (n : ℝ) ^ ((1 / 2 : ℂ) + (a : ℂ)).re
            ≤ (n : ℝ) ^ (A.H + 1) * 1 / 1 := by gcongr
          _ ≤ _ := by simpa using h4
    _ = (Y : ℝ) ^ (A.H + 2) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring

/-- `T^q ≤ L^{q₊}` for `1 ≤ T ≤ L`. -/
lemma zpow_le_of_one_le {T L : ℝ} (hT : 1 ≤ T) (hTL : T ≤ L) (q : ℤ) : T ^ q ≤ L ^ q.toNat := by
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Int.toNat_natCast]
    exact pow_le_pow_left₀ (by linarith) hTL n
  · rw [zpow_neg, zpow_natCast]
    have h0 : (-(n : ℤ)).toNat = 0 := by simp
    rw [h0, pow_zero]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hT)

/-- `Y → ∞` (indeed `Y ≥ log X` eventually). -/
lemma cutoffY_tendsto : Tendsto (fun X : ℝ => (cutoffY X : ℝ)) atTop atTop := by
  obtain ⟨X₁, hX₁⟩ := cutoff_large 0 1
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop X₁] with X hX
  obtain ⟨hL, -, h⟩ := hX₁ X hX
  have := (h 0 le_rfl (by positivity)).2
  simpa using this

end Transform

open Transform in
/-- **Truncation in the proof of Proposition 5.3.** -/
theorem truncationError : TruncationError := by
  intro m A W hA hW j c q ρ hρ
  have hsum : ∀ (χ : ℕ → ℤ) (x : ℝ), (∀ n : ℕ, |χ n| ≤ 1) → 0 < x →
      Summable (fun n : ℕ => uTerm A W j c χ x (n + 1)) :=
    fun χ x hχ hx => summable_uTerm hA j hW c hχ hx
  refine ⟨fun χ x hχ hx => ?_, fun Y T D hT => ?_, fun T d hTadm ε hε => ?_⟩
  · convert hsum χ x hχ hx using 2 with n
    unfold uTerm
    push_cast
    ring
  · unfold localZ
    refine measurable_const.mul ?_
    have hfun : (fun v : ℝ => combSum A W j c (fun n : ℕ => kronecker D n) (Real.exp (-(v * T)))) =
        fun v : ℝ => ∑' n : ℕ, uTerm A W j c (fun n : ℕ => kronecker D n)
          (Real.exp (-(v * T))) (n + 1) :=
      funext fun v => combSum_eq _ _ _ _ _ _
    rw [hfun]
    refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) (v : ℝ) => ∑ n ∈ Finset.range N,
      uTerm A W j c (fun n : ℕ => kronecker D n) (Real.exp (-(v * T))) (n + 1)) (fun N => ?_) ?_
    · refine Finset.measurable_fun_sum _ fun n _ => ?_
      unfold uTerm
      exact measurable_const.mul
        (measurable_comb_comp hW j c (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) T)
    · rw [tendsto_pi_nhds]
      intro v
      exact (hsum _ _ (fun n => kronecker_abs_le_one D n) (Real.exp_pos _)).hasSum.tendsto_sum_nat
  · set k : ℕ := (1 + q).toNat with hk
    set M' : ℕ := 2 * A.H + 7 with hM'
    obtain ⟨C, y₀, hC0, hy₀, hC⟩ := comb_bound hW j c (M := 2 * M') (by omega)
    obtain ⟨X₀, hX₀⟩ := cutoff_large d k
    filter_upwards [hTadm.1.eventually_ge_atTop 1, hTadm.2, eventually_ge_atTop X₀,
      cutoffY_tendsto.eventually_ge_atTop (max (max 1 (y₀ ^ 2)) (C * zeta2 / ε))]
      with X hT1 hT2 hX hY
    intro D v hv
    obtain ⟨hL0, hℓ1, hcut⟩ := hX₀ X hX
    have hT0 : 0 < T X := by linarith
    obtain ⟨hexp, hLk⟩ := hcut (T X) hT0.le hT2
    have hY1 : (1 : ℝ) ≤ cutoffY X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
    have hYy : y₀ ^ 2 ≤ (cutoffY X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
    have hYC : C * zeta2 / ε ≤ (cutoffY X : ℝ) := le_trans (le_max_right _ _) hY
    have hYpos : (0 : ℝ) < cutoffY X := by linarith
    have hTL : T X ≤ Real.log X :=
      hT2.trans (div_le_self hL0.le (one_le_pow₀ hℓ1))
    set x : ℝ := Real.exp (-(v * T X)) with hx
    have hx0 : 0 < x := Real.exp_pos _
    have hxinv : (x ^ 2)⁻¹ ≤ (cutoffY X : ℝ) := by
      have h1 : (x ^ 2)⁻¹ = Real.exp (v * T X) ^ 2 := by
        rw [hx, ← inv_pow, ← Real.exp_neg, neg_neg]
      rw [h1]
      refine le_trans ?_ hexp
      have h2 : Real.exp (v * T X) ≤ Real.exp (d * T X) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv hT0.le)
      gcongr
    have hYx : ∀ n : ℕ, cutoffY X + 1 ≤ n → y₀ ≤ n * x := by
      intro n hn
      have hnY : (cutoffY X : ℝ) ≤ n := by exact_mod_cast (show cutoffY X ≤ n by omega)
      have hx2 : 1 ≤ (cutoffY X : ℝ) * x ^ 2 := by
        calc (1 : ℝ) = (x ^ 2)⁻¹ * x ^ 2 := by field_simp
          _ ≤ (cutoffY X : ℝ) * x ^ 2 := by gcongr
      have h1 : y₀ ^ 2 ≤ ((n : ℝ) * x) ^ 2 := by
        calc y₀ ^ 2 ≤ (cutoffY X : ℝ) * 1 := by linarith
          _ ≤ (cutoffY X : ℝ) * ((cutoffY X : ℝ) * x ^ 2) := by gcongr
          _ = ((cutoffY X : ℝ) * x) ^ 2 := by ring
          _ ≤ ((n : ℝ) * x) ^ 2 := by gcongr
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
    have hs := hsum (fun n : ℕ => kronecker D n) x (fun n => kronecker_abs_le_one D n) hx0
    have htail := tail_norm_le hA j c (fun n => kronecker_abs_le_one D n) (M := 2 * M') (by omega)
      hC0.le hC hx0 (Y := cutoffY X) (by exact_mod_cast hY1) hYx
    have hdiff : localZ A W j c q ρ (cutoffY X) (T X) D v -
        localZTrunc A W j c q ρ (cutoffY X) (T X) D v =
        ((T X ^ (1 + q) : ℝ) : ℂ) * dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) *
          ∑' i : ℕ, uTerm A W j c (fun n : ℕ => kronecker D n) x (i + cutoffY X + 1) := by
      unfold localZ localZTrunc
      rw [← mul_sub, combSum_sub_trunc _ _ _ _ _ _ _ hs]
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hT0.le _)]
    have hB := norm_dirPoly_rho_le hA j hρ (cutoffY X) D (a := 1 / T X) (by positivity)
    have hTq : T X ^ (1 + q) ≤ (cutoffY X : ℝ) := (zpow_le_of_one_le hT1 hTL (1 + q)).trans hLk
    have hxM : (x ^ (2 * M'))⁻¹ ≤ (cutoffY X : ℝ) ^ M' := by
      rw [pow_mul, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hxinv M'
    calc T X ^ (1 + q) * ‖dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ)‖ *
          ‖∑' i : ℕ, uTerm A W j c (fun n : ℕ => kronecker D n) x (i + cutoffY X + 1)‖
        ≤ (cutoffY X : ℝ) * (cutoffY X : ℝ) ^ (A.H + 2) * (C * (cutoffY X : ℝ) ^ M' *
            ((cutoffY X : ℝ) ^ (2 * M' - (A.H + 3)))⁻¹ * zeta2) := by
          gcongr
          refine htail.trans ?_
          have hz := zeta2_nonneg
          gcongr
      _ = C * zeta2 / (cutoffY X : ℝ) := by
          rw [show 2 * M' - (A.H + 3) = (1 + (A.H + 2) + M') + 1 by omega]
          field_simp
          ring
      _ ≤ ε := by
          rw [div_le_iff₀ hYpos]
          rw [div_le_iff₀ hε] at hYC
          linarith

namespace Transform

variable {m : ℕ}

/-! ## Prime powers -/

/-- The summand of `primePowerSum`. -/
def ppTerm (A : ArithData m) (j : Fin m) (a : ℝ) (D : ℤ) (z : ℂ) (p ℓ : ℕ) : ℂ :=
  A.b j p ℓ * (kronecker D p : ℂ) ^ ℓ / ((ℓ : ℂ) * ((Real.sqrt p : ℝ) : ℂ) ^ ℓ) *
    ((p : ℂ) ^ (-((ℓ : ℂ) * (a : ℂ) * z)) - (p : ℂ) ^ (-((ℓ : ℂ) * (a : ℂ))))

/-- The terms `ℓ = 2` (primes `p ≤ √Y`) and `ℓ ≥ 3` of `primePowerSum`. -/
lemma primePowerSum_eq (A : ArithData m) (j : Fin m) {Y : ℕ} (hY : 2 ≤ Y) (a : ℝ) (D : ℤ)
    (z : ℂ) : primePowerSum A j Y a D z =
      ∑ p ∈ (Finset.range (Nat.sqrt Y + 1)).filter Nat.Prime, ppTerm A j a D z p 2 +
      ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
        ∑ ℓ ∈ (Finset.Icc 3 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y), ppTerm A j a D z p ℓ := by
  have h1 : ∀ p : ℕ, ∑ ℓ ∈ (Finset.Icc 2 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y),
      ppTerm A j a D z p ℓ = (if p ^ 2 ≤ Y then ppTerm A j a D z p 2 else 0) +
        ∑ ℓ ∈ (Finset.Icc 3 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y), ppTerm A j a D z p ℓ := by
    intro p
    have e : Finset.Icc 2 Y = insert 2 (Finset.Icc 3 Y) :=
      (Finset.insert_Icc_add_one_left_eq_Icc hY).symm
    rw [e, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp)]
    · simp
  have h2 : ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
      (if p ^ 2 ≤ Y then ppTerm A j a D z p 2 else 0) =
      ∑ p ∈ (Finset.range (Nat.sqrt Y + 1)).filter Nat.Prime, ppTerm A j a D z p 2 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hp, hp2⟩
      have := Nat.le_sqrt'.2 hp2
      exact ⟨by omega, hp⟩
    · rintro ⟨hpY, hp⟩
      have h3 : p ≤ Nat.sqrt Y := by omega
      have h4 := Nat.sqrt_le_self Y
      exact ⟨by omega, hp, Nat.le_sqrt'.1 h3⟩
  rw [show primePowerSum A j Y a D z = ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
      ∑ ℓ ∈ (Finset.Icc 2 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y), ppTerm A j a D z p ℓ from rfl]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, h2]

/-- `p^{-x} = e^{-x log p}`. -/
lemma natCast_cpow_neg_eq {p : ℕ} (hp : 0 < p) (x : ℂ) :
    (p : ℂ) ^ (-x) = Complex.exp (-(x * (Real.log p : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg p)]
  ring_nf

/-- `|p^{-b(1+it)} - p^{-b}| ≤ b |t| log p` for `b ≥ 0`. -/
lemma norm_cpow_sub_le {p : ℕ} (hp : 0 < p) {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ‖(p : ℂ) ^ (-((b : ℂ) * (1 + (t : ℂ) * I))) - (p : ℂ) ^ (-(b : ℂ))‖ ≤
      b * |t| * Real.log p := by
  rw [natCast_cpow_neg_eq hp, natCast_cpow_neg_eq hp]
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have h := NoiseCov.norm_cexp_sub_le ((b : ℂ) * (1 + (t : ℂ) * I)) (b : ℂ) b (by simp) (by simp)
    (Real.log p) hlog
  have h1 : Real.exp (-b * Real.log p) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : ‖(b : ℂ) - (b : ℂ) * (1 + (t : ℂ) * I)‖ = b * |t| := by
    rw [show (b : ℂ) - (b : ℂ) * (1 + (t : ℂ) * I) = -((b * t : ℝ) : ℂ) * I by push_cast; ring]
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hb]
  rw [h2] at h
  calc _ ≤ Real.log p * Real.exp (-b * Real.log p) * (b * |t|) := h
    _ ≤ Real.log p * 1 * (b * |t|) := by gcongr
    _ = _ := by ring

/-- `|b(p,ℓ) χ_D(p)^ℓ (p^{-ℓaz} - p^{-ℓa}) / (ℓ p^{ℓ/2})| ≤ H a |t| log p p^{-ℓ/2}`. -/
lemma norm_ppTerm_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (D : ℤ)
    (t : ℝ) {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    ‖ppTerm A j a D (1 + (t : ℂ) * I) p ℓ‖ ≤
      A.H * a * |t| * Real.log p * ((Real.sqrt p) ^ ℓ)⁻¹ := by
  unfold ppTerm
  have hb := hA.bound j p ℓ hp hℓ
  have hk := kronecker_norm_le_one D p
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hcp := norm_cpow_sub_le hp.pos (b := ℓ * a) (by positivity) t
  rw [show ((ℓ : ℂ) * (a : ℂ) * (1 + (t : ℂ) * I)) = (((ℓ : ℝ) * a : ℝ) : ℂ) * (1 + (t : ℂ) * I) by
      push_cast; ring,
    show ((ℓ : ℂ) * (a : ℂ)) = (((ℓ : ℝ) * a : ℝ) : ℂ) by push_cast; ring]
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hsqrt.le]
  calc ‖A.b j p ℓ‖ * ‖(kronecker D p : ℂ)‖ ^ ℓ / (ℓ * Real.sqrt p ^ ℓ) *
        ‖(p : ℂ) ^ (-((((ℓ : ℝ) * a : ℝ) : ℂ) * (1 + (t : ℂ) * I))) -
          (p : ℂ) ^ (-((((ℓ : ℝ) * a : ℝ) : ℂ)))‖
      ≤ A.H * 1 / (ℓ * Real.sqrt p ^ ℓ) * (ℓ * a * |t| * Real.log p) := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hk
    _ = A.H * a * |t| * Real.log p * ((Real.sqrt p) ^ ℓ)⁻¹ := by
        field_simp

/-- `∑_{ℓ ≥ 3} p^{-ℓ/2} ≤ 4 p^{-3/2}`. -/
lemma geom_sqrt_le {p : ℕ} (hp : p.Prime) {Y : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 3 Y) :
    ∑ ℓ ∈ S, ((Real.sqrt p) ^ ℓ)⁻¹ ≤ 4 * (Real.exp (-(1 / 2 * Real.log p)) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  set r : ℝ := (Real.sqrt p)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) hp0.le]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hr34 : r ≤ 3 / 4 := by
    rw [hr, inv_le_comm₀ hsqrt (by norm_num)]
    linarith
  have hS' : ∀ ℓ ∈ S, ((Real.sqrt p) ^ ℓ)⁻¹ = r ^ ℓ := fun ℓ _ => by rw [hr, inv_pow]
  rw [Finset.sum_congr rfl hS']
  have h1 : ∑ ℓ ∈ S, r ^ ℓ ≤ ∑ ℓ ∈ Finset.Ico 3 (Y + 1), r ^ ℓ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ℓ hℓ
      have := hS hℓ
      simp only [Finset.mem_Icc] at this
      simp only [Finset.mem_Ico]
      omega
    · intro ℓ _ _
      positivity
  have h2 := geom_sum_Ico_le_of_lt_one (m := 3) (n := Y + 1) hr0 (by linarith)
  have h3 : r ^ 3 / (1 - r) ≤ 4 * r ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ r ^ 3 := by positivity
    nlinarith
  have h4 : r ^ 3 = Real.exp (-(1 / 2 * Real.log p)) / p := by
    have hs : Real.exp (-(1 / 2 * Real.log p)) = (Real.sqrt p)⁻¹ := by
      rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0]
      ring_nf
    rw [hs, hr, inv_pow, div_eq_mul_inv, ← mul_inv]
    congr 1
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt hp0.le]
    ring
  linarith

/-- The terms `ℓ ≥ 3` are `O(a)`. -/
lemma norm_S3_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (D : ℤ)
    (t : ℝ) (Y : ℕ) :
    ‖∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
        ∑ ℓ ∈ (Finset.Icc 3 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y),
          ppTerm A j a D (1 + (t : ℂ) * I) p ℓ‖ ≤ 12 * Real.log 4 * A.H * a * |t| := by
  have hH : (0 : ℝ) ≤ A.H := Nat.cast_nonneg _
  calc _ ≤ ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
        ‖∑ ℓ ∈ (Finset.Icc 3 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y),
          ppTerm A j a D (1 + (t : ℂ) * I) p ℓ‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
        (4 * A.H * a * |t|) * (Real.log p * (Real.exp (-(1 / 2 * Real.log p)) / p)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.1 hp).2
        calc _ ≤ ∑ ℓ ∈ (Finset.Icc 3 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y),
              ‖ppTerm A j a D (1 + (t : ℂ) * I) p ℓ‖ := norm_sum_le _ _
          _ ≤ ∑ ℓ ∈ (Finset.Icc 3 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y),
              A.H * a * |t| * Real.log p * ((Real.sqrt p) ^ ℓ)⁻¹ := by
              apply Finset.sum_le_sum
              intro ℓ hℓ
              have : 3 ≤ ℓ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hℓ).1).1
              exact norm_ppTerm_le hA j ha D t hpp (by omega)
          _ = A.H * a * |t| * Real.log p * ∑ ℓ ∈ (Finset.Icc 3 Y).filter
              (fun ℓ : ℕ => p ^ ℓ ≤ Y), ((Real.sqrt p) ^ ℓ)⁻¹ := by rw [Finset.mul_sum]
          _ ≤ A.H * a * |t| * Real.log p * (4 * (Real.exp (-(1 / 2 * Real.log p)) / p)) := by
              have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
              gcongr
              exact geom_sqrt_le hpp _ (Finset.filter_subset _ _)
          _ = _ := by ring
    _ = (4 * A.H * a * |t|) * ∑ p ∈ Nat.primesLE Y,
        Real.log p * (Real.exp (-(1 / 2 * Real.log p)) / p) := by rw [Finset.mul_sum]; rfl
    _ ≤ (4 * A.H * a * |t|) * (Real.log 4 * (1 + 1 / (1 / 2))) := by
        gcongr
        exact sum_log_div_le (1 / 2) (by norm_num) Y
    _ = 12 * Real.log 4 * A.H * a * |t| := by ring

/-- The deterministic `ℓ = 2` summand, `b(p,2)/2 · (p^{-1-2az} - p^{-1-2a})`. -/
def gTerm (A : ArithData m) (j : Fin m) (a : ℝ) (z : ℂ) (p : ℕ) : ℂ :=
  A.b j p 2 / 2 * (1 / (p : ℂ) ^ (1 + (a : ℂ) * (2 * z)) - 1 / (p : ℂ) ^ (1 + (a : ℂ) * 2))

/-- `p^{-1-w} = p^{-1} p^{-w}`. -/
lemma one_div_cpow_one_add {p : ℕ} (hp : 0 < p) (w : ℂ) :
    1 / (p : ℂ) ^ (1 + w) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-w) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_add _ _ hp0, Complex.cpow_one, Complex.cpow_neg, one_div, mul_inv]

/-- `g_p(z) = b(p,2)/(2p) · (p^{-2az} - p^{-2a})`. -/
lemma gTerm_eq (A : ArithData m) (j : Fin m) (a : ℝ) (z : ℂ) {p : ℕ} (hp : 0 < p) :
    gTerm A j a z p = A.b j p 2 / (2 * p) *
      ((p : ℂ) ^ (-(((2 * a : ℝ) : ℂ) * z)) - (p : ℂ) ^ (-(((2 * a : ℝ) : ℂ)))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold gTerm
  rw [one_div_cpow_one_add hp, one_div_cpow_one_add hp,
    show (a : ℂ) * (2 * z) = ((2 * a : ℝ) : ℂ) * z by push_cast; ring,
    show (a : ℂ) * 2 = ((2 * a : ℝ) : ℂ) by push_cast; ring]
  field_simp

/-- The summand `ℓ = 2` is `χ_D(p)² g_p(z)`. -/
lemma ppTerm_two (A : ArithData m) (j : Fin m) (a : ℝ) (D : ℤ) (z : ℂ) {p : ℕ} (hp : 0 < p) :
    ppTerm A j a D z p 2 = (kronecker D p : ℂ) ^ 2 * gTerm A j a z p := by
  rw [gTerm_eq A j a z hp]
  unfold ppTerm
  have hsq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [hsq, show ((2 : ℕ) : ℂ) * (a : ℂ) * z = ((2 * a : ℝ) : ℂ) * z by push_cast; ring,
    show ((2 : ℕ) : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring]
  push_cast
  ring

/-- `|g_p(1+it)| ≤ H a |t| log p / p`. -/
lemma norm_gTerm_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (t : ℝ)
    {p : ℕ} (hp : p.Prime) :
    ‖gTerm A j a (1 + (t : ℂ) * I) p‖ ≤ A.H * a * |t| * (Real.log p / p) := by
  rw [gTerm_eq A j a _ hp.pos]
  have hb := hA.bound j p 2 hp (by norm_num)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcp := norm_cpow_sub_le hp.pos (b := 2 * a) (by positivity) t
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_two]
  calc ‖A.b j p 2‖ / (2 * p) * ‖(p : ℂ) ^ (-(((2 * a : ℝ) : ℂ) * (1 + (t : ℂ) * I))) -
        (p : ℂ) ^ (-(((2 * a : ℝ) : ℂ)))‖
      ≤ A.H / (2 * p) * (2 * a * |t| * Real.log p) := by gcongr
    _ = A.H * a * |t| * (Real.log p / p) := by field_simp

/-- Replacing `χ_D(p)²` by `1` costs only at the primes dividing `D`. -/
lemma norm_S2_sub_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (D : ℤ)
    (t : ℝ) (N : ℕ) :
    ‖∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ppTerm A j a D (1 + (t : ℂ) * I) p 2 -
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, gTerm A j a (1 + (t : ℂ) * I) p‖ ≤
      A.H * a * |t| * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (if (p : ℤ) ∣ D then Real.log p / p else 0) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  rw [ppTerm_two A j a D _ hpp.pos, show (kronecker D p : ℂ) ^ 2 * gTerm A j a (1 + (t : ℂ) * I) p -
      gTerm A j a (1 + (t : ℂ) * I) p =
      ((kronecker D p : ℂ) ^ 2 - 1) * gTerm A j a (1 + (t : ℂ) * I) p by ring, norm_mul]
  have hg := norm_gTerm_le hA j ha t hpp
  split_ifs with hd
  · rw [CharSumCLT.kronecker_prime_of_dvd hpp hd]
    simpa using hg
  · have h1 : ((kronecker D p : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast CharSumCLT.kronecker_prime_sq hpp hd
    rw [h1]
    simp

/-- The expected cost of the primes dividing `D`, under (4.1). -/
lemma expect_div_le {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) (hX : 1 ≤ X) (N : ℕ) :
    ∑ D ∈ auxRange X, w D * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (if (p : ℤ) ∣ D then Real.log p / p else 0) ≤
      2 * Real.log 4 + |C₀| * (Real.log X * X ^ (-(9 / 10 : ℝ))) * (Real.log 4 * N) := by
  set P := (Finset.range (N + 1)).filter Nat.Prime with hP
  have hswap : ∑ D ∈ auxRange X, w D * ∑ p ∈ P, (if (p : ℤ) ∣ D then Real.log p / p else 0) =
      ∑ p ∈ P, Real.log p / p * ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), w D := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    split_ifs <;> ring
  rw [hswap]
  set lam : ℝ := Real.log X * X ^ (-(9 / 10 : ℝ)) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg (Real.log_nonneg hX) (Real.rpow_nonneg (by linarith) _)
  have hC : C₀ * Real.log X * X ^ (-(9 / 10 : ℝ)) ≤ |C₀| * lam := by
    rw [hlam, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (Real.log_nonneg hX)) (Real.rpow_nonneg (by linarith) _)
  calc ∑ p ∈ P, Real.log p / p * ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), w D
      ≤ ∑ p ∈ P, Real.log p / p * (1 / p + |C₀| * lam) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.1 hp).2
        have h1 := hw.2.2.2.2 p hpp
        have : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
        gcongr
        linarith
    _ = ∑ p ∈ P, Real.log p * (Real.exp (-(1 * Real.log p)) / p) +
        |C₀| * lam * ∑ p ∈ P, Real.log p / p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.1 hp).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        rw [one_mul, Real.exp_neg, Real.exp_log hp0]
        ring
    _ ≤ Real.log 4 * (1 + 1 / 1) + |C₀| * lam * (Real.log 4 * N) := by
        gcongr
        · exact sum_log_div_le 1 one_pos N
        · calc ∑ p ∈ P, Real.log p / p ≤ ∑ p ∈ Nat.primesLE N, Real.log p := by
                apply Finset.sum_le_sum
                intro p hp
                have hpp : p.Prime := (Finset.mem_filter.1 hp).2
                exact div_le_self (Real.log_natCast_nonneg p)
                  (by exact_mod_cast hpp.one_lt.le)
            _ ≤ Real.log 4 * N := theta_le N
    _ = 2 * Real.log 4 + |C₀| * lam * (Real.log 4 * N) := by ring

/-- Markov's inequality for a finite weighted sum. -/
lemma markov_sum {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i ∈ s.filter (fun i : ι => δ < f i), w i ≤ (∑ i ∈ s, w i * f i) / δ := by
  rw [le_div_iff₀ hδ, Finset.sum_mul]
  calc ∑ i ∈ s.filter (fun i : ι => δ < f i), w i * δ
      ≤ ∑ i ∈ s.filter (fun i : ι => δ < f i), w i * f i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his, hfi⟩ := Finset.mem_filter.1 hi
        exact mul_le_mul_of_nonneg_left hfi.le (hw i his)
    _ ≤ ∑ i ∈ s, w i * f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i hi _ => mul_nonneg (hw i hi) (hf i hi)

/-- `a = 1/T → 0⁺`. -/
lemma inv_T_tendsto {T : ℝ → ℝ} (hT : Admissible T) :
    Tendsto (fun X : ℝ => 1 / T X) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (tendsto_inv_atTop_zero.comp hT.1).congr fun X => by simp [one_div]
  · filter_upwards [hT.1.eventually_gt_atTop 0] with X hX
    exact one_div_pos.2 hX

/-- `Y'^{-2a}/a → 0` with `Y' = ⌊√Y⌋`, `a = 1/T`. -/
lemma sqrt_cutoff_tendsto {T : ℝ → ℝ} (hT : Admissible T) :
    Tendsto (fun X : ℝ => ((Nat.sqrt (cutoffY X) : ℕ) : ℝ) ^ (-(2 * (1 / T X))) / (1 / T X))
      atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hT.1.eventually_gt_atTop 0] with X hX
    exact lt_of_lt_of_le hb (by positivity)
  · obtain ⟨X₁, hX₁⟩ := cutoff_asymp (64 / b ^ 2) 2 0 0
    filter_upwards [eventually_ge_atTop X₁, hT.1.eventually_ge_atTop 1, hT.2,
      eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX hT1 hT2 hXe
    obtain ⟨-, hY1, -, -, hK⟩ := hX₁ X hX
    have hK' := hK (T X) hT1 hT2
    have hT0 : 0 < T X := by linarith
    have hLe : Real.exp 1 ≤ Real.log X := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_le_log (Real.exp_pos _) hXe
    have hL0 : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hLe
    have hℓ1 : 1 ≤ Real.log (Real.log X) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hLe
    have hTL : T X ≤ Real.log X := hT2.trans (div_le_self hL0.le (one_le_pow₀ hℓ1))
    set Y := cutoffY X with hY
    set a : ℝ := 1 / T X with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := by rw [ha, div_le_one hT0]; exact hT1
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
    set Y' := Nat.sqrt Y with hY'
    have hY'1 : 1 ≤ Y' := Nat.sqrt_pos.2 hY1
    have hY'0 : (0 : ℝ) < Y' := by exact_mod_cast hY'1
    -- `Y ≤ 4 Y'^2`
    have hYY' : (Y : ℝ) / 4 ≤ (Y' : ℝ) ^ 2 := by
      have h1 := Nat.lt_succ_sqrt' Y
      have h2 : (Y'.succ) ^ 2 ≤ 4 * Y' ^ 2 := by
        have : Y'.succ ≤ 2 * Y' := by omega
        calc Y'.succ ^ 2 ≤ (2 * Y') ^ 2 := Nat.pow_le_pow_left this 2
          _ = 4 * Y' ^ 2 := by ring
      have h3 : Y ≤ 4 * Y' ^ 2 := by
        rw [← hY'] at h1
        omega
      have h4 : (Y : ℝ) ≤ 4 * (Y' : ℝ) ^ 2 := by exact_mod_cast h3
      linarith
    -- `Y'^{-2a} ≤ 4 Y^{-a}`
    have hpow : (Y' : ℝ) ^ (-(2 * a)) ≤ 4 * (Y : ℝ) ^ (-a) := by
      rw [show -(2 * a) = 2 * (-a) by ring, Real.rpow_mul hY'0.le, Real.rpow_two]
      calc ((Y' : ℝ) ^ 2) ^ (-a) ≤ ((Y : ℝ) / 4) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hYY' (by linarith)
        _ = (Y : ℝ) ^ (-a) * (4 : ℝ) ^ a := by
            rw [Real.div_rpow hY0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
              div_inv_eq_mul]
        _ ≤ (Y : ℝ) ^ (-a) * 4 := by
            gcongr
            calc (4 : ℝ) ^ a ≤ (4 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
              _ = 4 := Real.rpow_one 4
        _ = 4 * (Y : ℝ) ^ (-a) := by ring
    -- `Y^{-a} L ≤ b/8`
    have hYL : (Y : ℝ) ^ (-a) * Real.log X ≤ b / 8 := by
      have h1 : ((Y : ℝ) ^ (-a) * Real.log X) ^ 2 ≤ (b / 8) ^ 2 := by
        rw [Real.rpow_two] at hK'
        have hb2 : 0 < 64 / b ^ 2 := by positivity
        have : (64 / b ^ 2) * ((Y : ℝ) ^ (-a) * Real.log X) ^ 2 ≤ 1 := by
          calc (64 / b ^ 2) * ((Y : ℝ) ^ (-a) * Real.log X) ^ 2
              = 64 / b ^ 2 * ((Y : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ 2 := by
                rw [ha]; ring
            _ ≤ 1 := hK'
        rw [show (b / 8) ^ 2 = 1 / (64 / b ^ 2) by field_simp; ring]
        rw [le_div_iff₀ hb2]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
    calc (Y' : ℝ) ^ (-(2 * a)) / a = T X * (Y' : ℝ) ^ (-(2 * a)) := by
          rw [ha]; field_simp
      _ ≤ Real.log X * (4 * (Y : ℝ) ^ (-a)) := by gcongr
      _ = 4 * ((Y : ℝ) ^ (-a) * Real.log X) := by ring
      _ ≤ 4 * (b / 8) := by gcongr
      _ < b := by linarith

/-- `L X^{-9/10} ⌊√Y⌋ → 0`. -/
lemma lam_sqrt_tendsto :
    Tendsto (fun X : ℝ => Real.log X * X ^ (-(9 / 10 : ℝ)) * ((Nat.sqrt (cutoffY X) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨X₁, hX₁⟩ := cutoff_asymp 0 0 1 0
  have hlim := CharSumCLT.tendsto_log_mul_rpow_neg (r := 17 / 20) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have : 0 ≤ Real.log X := Real.log_nonneg hX
    positivity
  · filter_upwards [eventually_ge_atTop X₁] with X hX
    obtain ⟨hX1, hY1, hYY, -, -⟩ := hX₁ X hX
    have hX0 : 0 < X := by linarith
    have hL : 0 ≤ Real.log X := Real.log_nonneg hX1
    have h1 : ((Nat.sqrt (cutoffY X) : ℕ) : ℝ) ≤ X ^ (1 / 20 : ℝ) := by
      have h2 : Nat.sqrt (cutoffY X) ≤ cutoffY X * cutoffY X :=
        (Nat.sqrt_le_self _).trans (Nat.le_mul_of_pos_right _ hY1)
      calc ((Nat.sqrt (cutoffY X) : ℕ) : ℝ) ≤ ((cutoffY X * cutoffY X : ℕ) : ℝ) := by
            exact_mod_cast h2
        _ ≤ X ^ (1 / 20 : ℝ) := hYY
    calc Real.log X * X ^ (-(9 / 10 : ℝ)) * ((Nat.sqrt (cutoffY X) : ℕ) : ℝ)
        ≤ Real.log X * X ^ (-(9 / 10 : ℝ)) * X ^ (1 / 20 : ℝ) := by gcongr
      _ = Real.log X * X ^ (-(17 / 20 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hX0]
          norm_num

/-- The deterministic `ℓ = 2` sum plus `(κ/2) log z`, as half the difference of the truncated
`orth₃` series minus their logarithmic parts, at `2az` and at `2a` (for any `G₀`). -/
lemma S2_identity (A : ArithData m) (j : Fin m) {a : ℝ} (ha : 0 < a) (N : ℕ) (t : ℝ) (G0 : ℂ) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, gTerm A j a (1 + (t : ℂ) * I) p +
        ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) =
      (1 / 2 : ℂ) * ((∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          A.b j p 2 / (p : ℂ) ^ (1 + (a : ℂ) * (2 * (1 + (t : ℂ) * I))) -
          (A.κ j : ℂ) * Complex.log (1 / ((a : ℂ) * (2 * (1 + (t : ℂ) * I)))) - G0) -
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, A.b j p 2 / (p : ℂ) ^ (1 + (a : ℂ) * 2) -
          (A.κ j : ℂ) * Complex.log (1 / ((a : ℂ) * 2)) - G0)) := by
  have hz : 0 < (1 + (t : ℂ) * I).re := by simp
  have h1 : Complex.log (1 / ((a : ℂ) * (2 * (1 + (t : ℂ) * I)))) =
      -(Real.log (2 * a) : ℂ) - Complex.log (1 + (t : ℂ) * I) := by
    rw [show (a : ℂ) * (2 * (1 + (t : ℂ) * I)) = ((2 * a : ℝ) : ℂ) * (1 + (t : ℂ) * I) by
      push_cast; ring]
    exact NoiseCov.log_one_div_mul (2 * a) (by positivity) _ hz
  have h2 : Complex.log (1 / ((a : ℂ) * 2)) = -(Real.log (2 * a) : ℂ) := by
    rw [show (a : ℂ) * 2 = ((2 * a : ℝ) : ℂ) * 1 by push_cast; ring,
      NoiseCov.log_one_div_mul (2 * a) (by positivity) 1 (by simp), Complex.log_one, sub_zero]
  rw [h1, h2]
  unfold gTerm
  rw [Finset.sum_congr rfl (fun p _ => (by ring : A.b j p 2 / 2 *
      (1 / (p : ℂ) ^ (1 + (a : ℂ) * (2 * (1 + (t : ℂ) * I))) - 1 / (p : ℂ) ^ (1 + (a : ℂ) * 2)) =
      (1 / 2 : ℂ) * (A.b j p 2 / (p : ℂ) ^ (1 + (a : ℂ) * (2 * (1 + (t : ℂ) * I)))) -
        (1 / 2 : ℂ) * (A.b j p 2 / (p : ℂ) ^ (1 + (a : ℂ) * 2))))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

end Transform

open Transform Classical in
/-- **The prime powers in the proof of Proposition 5.1.** -/
theorem primePowerTerms : PrimePowerTerms := by
  intro m A hA j C₀ R T w hTadm hw ε hε
  obtain ⟨r, hr, G, hGd, hGeq⟩ := hA.orth₃ j
  have hc : ∀ p : ℕ, p.Prime → ‖A.b j p 2‖ ≤ A.H := fun p hp => hA.bound j p 2 hp (by norm_num)
  have ha := inv_T_tendsto hTadm
  have hY'1 : ∀ᶠ X in atTop, 1 ≤ Nat.sqrt (cutoffY X) := by
    filter_upwards [cutoffY_tendsto.eventually_ge_atTop 1] with X hX
    exact Nat.sqrt_pos.2 (by exact_mod_cast (show (0 : ℝ) < cutoffY X by linarith))
  have hY'2 := sqrt_cutoff_tendsto hTadm
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ (univ : Set ℝ) with hK
  set M : ℝ := 2 + 2 * |R| with hM
  have hζ1 : ∀ ts ∈ K, ((fun ts : ℝ × ℝ => (2 : ℂ) * (1 + (ts.1 : ℂ) * I)) ts).re = 2 ∧
      ‖(fun ts : ℝ × ℝ => (2 : ℂ) * (1 + (ts.1 : ℂ) * I)) ts‖ ≤ M := by
    intro ts hts
    refine ⟨by simp, ?_⟩
    have := NoiseCov.norm_one_add_mul_I_le ts.1 R (mem_prod.1 hts).1
    simp only
    rw [norm_mul, Complex.norm_two, hM]
    linarith
  have hζ2 : ∀ ts ∈ K, ((fun _ : ℝ × ℝ => (2 : ℂ)) ts).re = 2 ∧
      ‖(fun _ : ℝ × ℝ => (2 : ℂ)) ts‖ ≤ M := by
    intro ts _
    refine ⟨by simp, ?_⟩
    simp only [Complex.norm_two, hM]
    linarith [abs_nonneg R]
  have e1 := NoiseCov.single_lim (fun p : ℕ => A.b j p 2) A.H hc
    (fun w : ℂ => (A.κ j : ℂ) * Complex.log (1 / w)) r hr G hGd hGeq (fun X : ℝ => 1 / T X)
    (fun X : ℝ => Nat.sqrt (cutoffY X)) ha hY'1 hY'2 K _ M hζ1 (ε / 3) (by positivity)
  have e2 := NoiseCov.single_lim (fun p : ℕ => A.b j p 2) A.H hc
    (fun w : ℂ => (A.κ j : ℂ) * Complex.log (1 / w)) r hr G hGd hGeq (fun X : ℝ => 1 / T X)
    (fun X : ℝ => Nat.sqrt (cutoffY X)) ha hY'1 hY'2 K _ M hζ2 (ε / 3) (by positivity)
  have ha0 : Tendsto (fun X : ℝ => 1 / T X) atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 ha).1
  have e3 : ∀ᶠ X in atTop, 12 * Real.log 4 * A.H * (1 / T X) * |R| ≤ ε / 3 := by
    have h : Tendsto (fun X : ℝ => 12 * Real.log 4 * A.H * (1 / T X) * |R|) atTop (𝓝 0) := by
      simpa using (ha0.const_mul (12 * Real.log 4 * A.H)).mul_const |R|
    exact h.eventually (ge_mem_nhds (by positivity))
  set Bnd : ℝ → ℝ := fun X : ℝ => A.H * (1 / T X) * |R| * (2 * Real.log 4 + |C₀| * Real.log 4 *
    (Real.log X * X ^ (-(9 / 10 : ℝ)) * ((Nat.sqrt (cutoffY X) : ℕ) : ℝ))) with hBnd_def
  have hBnd : Tendsto (fun X : ℝ => Bnd X / (ε / 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℝ => A.H * (1 / T X) * |R|) atTop (𝓝 0) := by
      simpa using (ha0.const_mul (A.H : ℝ)).mul_const |R|
    have h2 : Tendsto (fun X : ℝ => 2 * Real.log 4 + |C₀| * Real.log 4 *
        (Real.log X * X ^ (-(9 / 10 : ℝ)) * ((Nat.sqrt (cutoffY X) : ℕ) : ℝ))) atTop
        (𝓝 (2 * Real.log 4 + |C₀| * Real.log 4 * 0)) :=
      tendsto_const_nhds.add (lam_sqrt_tendsto.const_mul _)
    have h3 := (h1.mul h2).div_const (ε / 3)
    rw [show (0 : ℝ) * (2 * Real.log 4 + |C₀| * Real.log 4 * 0) / (ε / 3) = 0 by ring] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBnd ?_ ?_
  · filter_upwards [hw] with X hwX
    exact Finset.sum_nonneg fun D _ => hwX.1 D
  · filter_upwards [hw, e1, e2, e3, cutoffY_tendsto.eventually_ge_atTop 2,
      hTadm.1.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)] with X hwX h1 h2 h3 hY2 hT1 hX1
    have hT0 : 0 < T X := by linarith
    have ha0 : 0 < 1 / T X := by positivity
    have hYge : 2 ≤ cutoffY X := by exact_mod_cast hY2
    set E : ℤ → ℝ := fun D : ℤ => A.H * (1 / T X) * |R| *
      ∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
        (if (p : ℤ) ∣ D then Real.log p / p else 0) with hE
    have hS0 : ∀ D : ℤ, 0 ≤ ∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
        (if (p : ℤ) ∣ D then Real.log p / p else 0) := by
      intro D
      refine Finset.sum_nonneg fun p _ => ?_
      split_ifs
      · exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      · exact le_rfl
    have hE0 : ∀ D : ℤ, 0 ≤ E D := fun D => by
      have := hS0 D
      simp only [hE]
      positivity
    have hsub : (auxRange X).filter (fun D : ℤ => ¬ ∀ t ∈ Icc (-R) R,
        ‖primePowerSum A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) +
          ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε) ⊆
        (auxRange X).filter (fun D : ℤ => ε / 3 < E D) := by
      intro D hD
      rw [Finset.mem_filter] at hD ⊢
      refine ⟨hD.1, ?_⟩
      by_contra hcon0
      have hcon : E D ≤ ε / 3 := not_lt.mp hcon0
      apply hD.2
      intro t ht
      have ht' : |t| ≤ |R| := by
        have : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
        linarith [le_abs_self R]
      rw [primePowerSum_eq A j hYge]
      have hA2 := norm_S2_sub_le hA j ha0.le D t (Nat.sqrt (cutoffY X))
      have hA2' : A.H * (1 / T X) * |t| *
          ∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
            (if (p : ℤ) ∣ D then Real.log p / p else 0) ≤ ε / 3 := by
        refine le_trans ?_ hcon
        simp only [hE]
        have := hS0 D
        gcongr
      have hA3 : ‖∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
          gTerm A j (1 / T X) (1 + (t : ℂ) * I) p +
          ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε / 3 := by
        rw [S2_identity A j ha0 (Nat.sqrt (cutoffY X)) t (G 0)]
        have g1 := h1 (t, 0) ⟨ht, mem_univ _⟩
        have g2 := h2 (t, 0) ⟨ht, mem_univ _⟩
        simp only at g1 g2
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
        have := norm_sub_le
          (∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
            A.b j p 2 / (p : ℂ) ^ (1 + ((1 / T X : ℝ) : ℂ) * (2 * (1 + (t : ℂ) * I))) -
            (A.κ j : ℂ) * Complex.log (1 / (((1 / T X : ℝ) : ℂ) * (2 * (1 + (t : ℂ) * I)))) -
              G 0)
          (∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
            A.b j p 2 / (p : ℂ) ^ (1 + ((1 / T X : ℝ) : ℂ) * 2) -
            (A.κ j : ℂ) * Complex.log (1 / (((1 / T X : ℝ) : ℂ) * 2)) - G 0)
        linarith
      have hA4 := norm_S3_le hA j ha0.le D t (cutoffY X)
      have hA4' : 12 * Real.log 4 * A.H * (1 / T X) * |t| ≤ ε / 3 := by
        refine le_trans ?_ h3
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        gcongr
      set S2 := ∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
        ppTerm A j (1 / T X) D (1 + (t : ℂ) * I) p 2
      set S2' := ∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
        gTerm A j (1 / T X) (1 + (t : ℂ) * I) p
      set S3 := ∑ p ∈ (Finset.range (cutoffY X + 1)).filter Nat.Prime,
        ∑ ℓ ∈ (Finset.Icc 3 (cutoffY X)).filter (fun ℓ : ℕ => p ^ ℓ ≤ cutoffY X),
          ppTerm A j (1 / T X) D (1 + (t : ℂ) * I) p ℓ
      set Lg := ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)
      calc ‖S2 + S3 + Lg‖ = ‖(S2 - S2') + (S2' + Lg) + S3‖ := by ring_nf
        _ ≤ ‖S2 - S2'‖ + ‖S2' + Lg‖ + ‖S3‖ := norm_add₃_le
        _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    calc ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ ∀ t ∈ Icc (-R) R,
          ‖primePowerSum A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) +
            ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε), w X D
        ≤ ∑ D ∈ (auxRange X).filter (fun D : ℤ => ε / 3 < E D), w X D :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun D _ _ => hwX.1 D
      _ ≤ (∑ D ∈ auxRange X, w X D * E D) / (ε / 3) :=
          markov_sum _ _ _ (fun D _ => hwX.1 D) (fun D _ => hE0 D) (by positivity)
      _ ≤ Bnd X / (ε / 3) := by
          gcongr
          have hexp := expect_div_le hwX hX1 (Nat.sqrt (cutoffY X))
          have hc0 : 0 ≤ A.H * (1 / T X) * |R| := by positivity
          calc ∑ D ∈ auxRange X, w X D * E D
              = A.H * (1 / T X) * |R| * ∑ D ∈ auxRange X, w X D *
                  ∑ p ∈ (Finset.range (Nat.sqrt (cutoffY X) + 1)).filter Nat.Prime,
                    (if (p : ℤ) ∣ D then Real.log p / p else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun D _ => ?_
                simp only [hE]
                ring
            _ ≤ A.H * (1 / T X) * |R| * (2 * Real.log 4 + |C₀| *
                (Real.log X * X ^ (-(9 / 10 : ℝ))) *
                (Real.log 4 * ((Nat.sqrt (cutoffY X) : ℕ) : ℝ))) := by gcongr
            _ = Bnd X := by simp only [hBnd_def]; ring

end

end LocalSigns
