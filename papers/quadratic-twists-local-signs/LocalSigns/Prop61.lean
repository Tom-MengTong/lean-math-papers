import LocalSigns.Interfaces4b

set_option autoImplicit false

/-!
# From unbounded pairings to Proposition 6.1

Apply the splitting formula on compact subintervals of (b, 2b), then intersect
over rational endpoints. The conclusion holds for all directions simultaneously.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace Prop61

/-! ## Deterministic algebra -/

/-- The linear step from `LapPairLinear` (with `c = 1`). -/
theorem lapPair_one_add (θ : ℝ) (A Q : ℂ → ℂ)
    (hA : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z)))
    (hAQ : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z) * Q z))
    (φ : ℝ → ℝ) (hφ : IsTest φ) :
    lapPair (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (A z) * (1 + Q z))) 1 φ =
      lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z)) 1 φ +
        lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z) * Q z) 1 φ := by
  have h := (lapPairLinear_holds _ _ hA hAQ φ φ hφ hφ 1 one_pos 1 0).1
  have hfun : (fun z : ℂ => z ^ (θ : ℂ) * (Complex.exp (A z) * (1 + Q z))) =
      fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z) + 1 * (z ^ (θ : ℂ) * Complex.exp (A z) * Q z) := by
    funext (z : ℂ)
    ring
  rw [hfun, h, one_mul]

/-- The change of coordinates: with `c'_{jl} = c_{jl} e^{-Q_j(1)}`, the pairing in the
coordinates `e^{G}` equals the pairing in the coordinates `e^{A}(1 + Q)`. -/
theorem dirPair_coordChange {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (G A Q : Fin m → ℂ → ℂ) (c : (j : Fin m) → Fin (r j) → ℂ) (φ : ℝ → ℝ)
    (hsplit : ∀ (j : Fin m) (l : Fin (r j)),
      lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (G j z)) 1 φ =
        Complex.exp (-(Q j 1)) *
          (lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (A j z)) 1 φ +
            lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (A j z) * Q j z) 1 φ))
    (hone : ∀ (j : Fin m) (l : Fin (r j)),
      lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * (Complex.exp (A j z) * (1 + Q j z))) 1 φ =
        lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (A j z)) 1 φ +
          lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (A j z) * Q j z) 1 φ) :
    dirPair r θ (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z)) c φ =
      dirPair r θ (fun (j : Fin m) (z : ℂ) => Complex.exp (A j z) * (1 + Q j z))
        (fun (j : Fin m) (l : Fin (r j)) => c j l * Complex.exp (-(Q j 1))) φ := by
  unfold dirPair
  refine Finset.sum_congr rfl fun (j : Fin m) (_ : j ∈ Finset.univ) => ?_
  refine Finset.sum_congr rfl fun (l : Fin (r j)) (_ : l ∈ Finset.univ) => ?_
  rw [hsplit j l, hone j l]
  ring_nf

/-- `c'` stays in `coeffSpace` when `Q_j(1)` is real at the real indices. -/
theorem coordChange_mem {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ) (Q : Fin m → ℂ → ℂ)
    (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r)
    (hQ : ∀ j : Fin m, isReal j → (Q j 1).im = 0) :
    (fun (j : Fin m) (l : Fin (r j)) => c j l * Complex.exp (-(Q j 1))) ∈ coeffSpace isReal r := by
  intro (j : Fin m) (hj : isReal j) (l : Fin (r j))
  have hq : Q j 1 = ((Q j 1).re : ℂ) := Complex.ext (by simp) (by simp [hQ j hj])
  have he : (Complex.exp (-(Q j 1))).im = 0 := by
    rw [hq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_im]
  have hcj : (c j l).im = 0 := hc j hj l
  simp [Complex.mul_im, he, hcj]

/-- `c' ≠ 0` when `c ≠ 0`. -/
theorem coordChange_ne_zero {m : ℕ} (r : Fin m → ℕ) (Q : Fin m → ℂ → ℂ)
    (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ≠ 0) :
    (fun (j : Fin m) (l : Fin (r j)) => c j l * Complex.exp (-(Q j 1))) ≠ 0 := by
  intro (h : (fun (j : Fin m) (l : Fin (r j)) => c j l * Complex.exp (-(Q j 1))) = 0)
  apply hc
  funext (j : Fin m) (l : Fin (r j))
  have := congrFun (congrFun h j) l
  simp only [Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false] at this
  exact this

/-- Linearity of `dirPair` in the test function, for all tests, when every
`z^{θ_{jl}} F_j` is admissible. -/
theorem dirPair_linear {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (F : Fin m → ℂ → ℂ) (c : (j : Fin m) → Fin (r j) → ℂ)
    (hF : ∀ (j : Fin m) (l : Fin (r j)),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * F j z))
    (φ ψ : ℝ → ℝ) (hφ : IsTest φ) (hψ : IsTest ψ) (s : ℝ) :
    dirPair r θ F c (fun v : ℝ => φ v + s * ψ v) = dirPair r θ F c φ + s * dirPair r θ F c ψ := by
  unfold dirPair
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun (j : Fin m) (_ : j ∈ Finset.univ) => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun (l : Fin (r j)) (_ : l ∈ Finset.univ) => ?_
  rw [(lapPairLinear_holds _ _ (hF j l) (hF j l) φ ψ hφ hψ 1 one_pos 0 s).2, mul_add,
    Complex.add_re, mul_left_comm, Complex.re_ofReal_mul]

/-- Both signs from unboundedness: if the pairing is linear on all tests and not bounded on
`[α, β] ⊂ (a, a')`, then by `positiveBounded` (applied to `L` and `-L`) it takes both strict
signs on nonnegative tests supported in `(a, a')`. -/
theorem both_signs (L : (ℝ → ℝ) → ℝ)
    (hlin : ∀ φ ψ : ℝ → ℝ, IsTest φ → IsTest ψ → ∀ s : ℝ,
      L (fun v : ℝ => φ v + s * ψ v) = L φ + s * L ψ)
    (a a' α β : ℝ) (haα : a < α) (hβa' : β < a')
    (hunb : ¬ ∃ M : ℝ, ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Icc α β → ∀ K : ℝ,
      (∀ v : ℝ, |φ v| ≤ K) → |L φ| ≤ M * K) :
    ∃ φp φm : ℝ → ℝ, IsTest φp ∧ IsTest φm ∧ (∀ v : ℝ, 0 ≤ φp v) ∧ (∀ v : ℝ, 0 ≤ φm v) ∧
      tsupport φp ⊆ Ioo a a' ∧ tsupport φm ⊆ Ioo a a' ∧ 0 < L φp ∧ L φm < 0 := by
  have hm : ∃ φ : ℝ → ℝ, IsTest φ ∧ (∀ v : ℝ, 0 ≤ φ v) ∧ tsupport φ ⊆ Ioo a a' ∧ L φ < 0 := by
    by_contra hcon
    push Not at hcon
    exact hunb (positiveBounded L a a' hlin hcon α β haα hβa')
  have hp : ∃ φ : ℝ → ℝ, IsTest φ ∧ (∀ v : ℝ, 0 ≤ φ v) ∧ tsupport φ ⊆ Ioo a a' ∧ 0 < L φ := by
    by_contra hcon
    push Not at hcon
    apply hunb
    have hlin' : ∀ φ ψ : ℝ → ℝ, IsTest φ → IsTest ψ → ∀ s : ℝ,
        (fun χ : ℝ → ℝ => -L χ) (fun v : ℝ => φ v + s * ψ v) =
          (fun χ : ℝ → ℝ => -L χ) φ + s * (fun χ : ℝ → ℝ => -L χ) ψ := by
      intro (φ : ℝ → ℝ) (ψ : ℝ → ℝ) (hφ : IsTest φ) (hψ : IsTest ψ) (s : ℝ)
      simp only [hlin φ ψ hφ hψ s]
      ring
    have hpos' : ∀ φ : ℝ → ℝ, IsTest φ → (∀ v : ℝ, 0 ≤ φ v) → tsupport φ ⊆ Ioo a a' →
        0 ≤ (fun χ : ℝ → ℝ => -L χ) φ := by
      intro (φ : ℝ → ℝ) (hφ : IsTest φ) (h0 : ∀ v : ℝ, 0 ≤ φ v) (hs : tsupport φ ⊆ Ioo a a')
      exact neg_nonneg.2 (hcon φ hφ h0 hs)
    obtain ⟨M, hM⟩ := positiveBounded (fun χ : ℝ → ℝ => -L χ) a a' hlin' hpos' α β haα hβa'
    refine ⟨M, fun (φ : ℝ → ℝ) (hφ : IsTest φ) (hs : tsupport φ ⊆ Icc α β) (K : ℝ)
      (hK : ∀ v : ℝ, |φ v| ≤ K) => ?_⟩
    have := hM φ hφ hs K hK
    rwa [abs_neg] at this
  obtain ⟨φp, hpt, hp0, hps, hpL⟩ := hp
  obtain ⟨φm, hmt, hm0, hms, hmL⟩ := hm
  exact ⟨φp, φm, hpt, hmt, hp0, hm0, hps, hms, hpL, hmL⟩

/-- Every interval `(a, a')` with `0 < a` contains some `[α, β] ⊂ (b, 2b)` with `b, α, β`
rational. -/
theorem exists_rat_triple (a a' : ℝ) (ha : 0 < a) (haa' : a < a') :
    ∃ q : ℚ × ℚ × ℚ, 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < q.2.1 ∧ (q.2.1 : ℝ) < q.2.2 ∧
      (q.2.2 : ℝ) < 2 * q.1 ∧ a < q.2.1 ∧ (q.2.2 : ℝ) < a' := by
  obtain ⟨b, hab, hba'⟩ := exists_rat_btwn haa'
  have hb : (0 : ℝ) < b := ha.trans hab
  have hlt : (b : ℝ) < min (2 * (b : ℝ)) a' := lt_min (by linarith) hba'
  obtain ⟨α, hbα, hαm⟩ := exists_rat_btwn hlt
  obtain ⟨β, hαβ, hβm⟩ := exists_rat_btwn hαm
  exact ⟨(b, α, β), hb, hbα, hαβ, lt_of_lt_of_le hβm (min_le_left _ _), hab.trans hbα,
    lt_of_lt_of_le hβm (min_le_right _ _)⟩

/-! ## Versions -/

/-- Versions `A_j` of the noise integral on `(0, b)`. -/
theorem exists_versions_A {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ)
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (b : ℝ) :
    ∃ A : Fin m → ℂ → Ω → ℂ,
      (∀ j : Fin m, Measurable (fun p : Ω × ℂ => A j p.2 p.1)) ∧
      (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => A j z x) {z : ℂ | 0 < z.re}) ∧
      (∀ (j : Fin m) (z : ℂ), 0 < z.re →
        A j z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z)) := by
  obtain ⟨hkm, hkd, hkg⟩ := noiseKernelDominated
  have h : ∀ j : Fin m, ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod (noiseSigma W (Ioo 0 b)) (borel ℂ)]
        (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j ((Ioo 0 b).indicator (noiseKernel z)) :=
    fun j : Fin m => noiseGVersionOn Ω μ inferInstance m W hW isReal j noiseKernel (Ioo 0 b)
      measurableSet_Ioo (fun (z : ℂ) (_ : 0 < z.re) => hkm z)
      (fun (u : ℝ) (_ : 0 < u) => (hkd u).differentiableOn) hkg
  choose A hAm hAd hAv using h
  refine ⟨A, fun j : Fin m => (hAm j).mono ?_ le_rfl, hAd, hAv⟩
  exact MeasurableSpace.prod_mono (NoiseRestrict.noiseSigma_le hW _) le_rfl

/-- Versions `Q_j` of the integral of `qKernel` on `(b, ∞)`. -/
theorem exists_versions_Q {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ)
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (b : ℝ) (hb : 0 < b) :
    ∃ Q : Fin m → ℂ → Ω → ℂ,
      (∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1)) ∧
      (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Q j z x) {z : ℂ | 0 < z.re}) ∧
      (∀ (j : Fin m) (z : ℂ), 0 < z.re →
        Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioi b) z)) := by
  obtain ⟨hkm, hkd, hkg⟩ := qKernelDominated b hb
  have h : ∀ j : Fin m, ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod (noiseSigma W univ) (borel ℂ)]
        (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j (univ.indicator (qKernelOn (Ioi b) z)) :=
    fun j : Fin m => noiseGVersionOn Ω μ inferInstance m W hW isReal j (qKernelOn (Ioi b)) univ
      MeasurableSet.univ (fun (z : ℂ) (_ : 0 < z.re) => hkm z)
      (fun (u : ℝ) (hu : 0 < u) => (hkd u hu).differentiableOn) hkg
  choose Q hQm hQd hQv using h
  refine ⟨Q, fun j : Fin m => (hQm j).mono ?_ le_rfl, hQd, fun (j : Fin m) (z : ℂ)
    (hz : 0 < z.re) => ?_⟩
  · exact MeasurableSpace.prod_mono (NoiseRestrict.noiseSigma_le hW _) le_rfl
  · have := hQv j z hz
    rwa [Set.indicator_univ] at this

/-- `qKernelOn (Ioi b)` satisfies `k(z̄) = conj k(z)`. -/
theorem qKernelOn_conj (b : ℝ) (z : ℂ) (u : ℝ) :
    qKernelOn (Ioi b) ((starRingEnd ℂ) z) u = (starRingEnd ℂ) (qKernelOn (Ioi b) z u) := by
  by_cases hu : u ∈ Ioi b
  · simp only [qKernelOn, Set.indicator_of_mem hu, qKernel]
    rw [map_div₀, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  · simp only [qKernelOn, Set.indicator_of_notMem hu, map_zero]

/-! ## One `b` and one interval -/

/-- **One triple.** For `b > 0` and `[α, β] ⊂ (b, 2b)`, almost surely no nonzero direction is
bounded on `[α, β]` in the coordinates `e^{G}` of `Proposition_6_1`. -/
theorem ae_unbdd (hnc : NewCoordOsc) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ)
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ) (hr : ∀ j : Fin m, 0 < r j)
    (hqs : ∀ j : Fin m, StrictMono (qs j))
    (hθ : ∀ j : Fin m, -(1 / 2 : ℝ) ≤ (qs j ⟨0, hr j⟩ : ℝ) - κ j / 2)
    (G : Fin m → ℂ → Ω → ℂ) (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (hGd : ∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re})
    (hGv : ∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG isReal W j z)
    (b α β : ℝ) (hb : 0 < b) (hbα : b < α) (hαβ : α < β) (hβ : β < 2 * b) :
    ∀ᵐ x ∂μ, ∀ c : (j : Fin m) → Fin (r j) → ℂ, c ∈ coeffSpace isReal r → c ≠ 0 →
      ¬ ∃ M : ℝ, ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Icc α β → ∀ K : ℝ,
        (∀ v : ℝ, |φ v| ≤ K) →
        |dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c φ| ≤
          M * K := by
  obtain ⟨A, hAm, hAd, hAv⟩ := exists_versions_A μ W hW isReal b
  obtain ⟨Q, hQm, hQd, hQv⟩ := exists_versions_Q μ W hW isReal b hb
  have hsplit : ∀ᵐ x ∂μ, ∀ j : Fin m,
      ∀ (θ : ℝ) (φ : ℝ → ℝ), IsTest φ → tsupport φ ⊆ Iio (2 * b) →
        lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (G j z x)) 1 φ =
          Complex.exp (-(Q j 1 x)) *
            (lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x)) 1 φ +
              lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x) * Q j z x) 1 φ) := by
    refine ae_all_iff.2 fun j : Fin m => ?_
    filter_upwards [splitPairing_holds Ω μ inferInstance m W hW isReal j b hb (G j) (A j) (Q j)
      (hGm j) (hAm j) (hQm j) (hGd j) (hAd j) (hQd j) (hGv j) (hAv j) (hQv j)] with (x : Ω) hx
    exact hx.2
  have hadm : ∀ᵐ x ∂μ, ∀ j : Fin m, ∀ θ : ℝ,
      LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x)) ∧
      LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A j z x) * Q j z x) :=
    ae_all_iff.2 fun j : Fin m => truncatedAdmissible Ω μ inferInstance m W hW isReal j b (Ioi b)
      hb measurableSet_Ioi subset_rfl (A j) (Q j) (hAm j) (hQm j) (hAd j) (hQd j) (hAv j) (hQv j)
  have hreal : ∀ᵐ x ∂μ, ∀ j : Fin m, isReal j → (Q j 1 x).im = 0 := by
    refine ae_all_iff.2 fun j : Fin m => ?_
    by_cases hj : isReal j
    · have hc : ∀ᵐ x ∂μ, ContinuousOn (fun z : ℂ => Q j z x) {z : ℂ | 0 < z.re} := by
        filter_upwards [hQd j] with (x : Ω) hx
        exact hx.continuousOn
      filter_upwards [realIndexConj Ω μ inferInstance m W hW isReal j hj (qKernelOn (Ioi b))
        (fun (z : ℂ) (hz : 0 < z.re) =>
          Split.memLp_qKernelOn (Ioi b) measurableSet_Ioi b hb Ioi_subset_Ici_self z hz)
        (fun (z : ℂ) (_ : 0 < z.re) (u : ℝ) => qKernelOn_conj b z u) (Q j) hc (hQv j)]
        with (x : Ω) hx
      intro (_ : isReal j)
      have h1 := hx 1 (by simp)
      rw [map_one] at h1
      exact Complex.conj_eq_iff_im.1 h1.symm
    · exact Filter.Eventually.of_forall fun (x : Ω) (h : isReal j) => absurd h hj
  filter_upwards [hnc Ω μ inferInstance m W hW isReal r qs κ hr hqs hθ b α β hb hbα hαβ hβ A Q
    hAm hQm hAd hQd hAv hQv, hsplit, hadm, hreal] with (x : Ω) hx hsx hax hrx
  intro (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r) (hc0 : c ≠ 0)
  rintro ⟨M, hM⟩
  refine hx _ (coordChange_mem isReal r (fun (j : Fin m) (z : ℂ) => Q j z x) c hc hrx)
    (coordChange_ne_zero r (fun (j : Fin m) (z : ℂ) => Q j z x) c hc0) ⟨M, ?_⟩
  intro (φ : ℝ → ℝ) (hφ : IsTest φ) (hs : tsupport φ ⊆ Icc α β) (K : ℝ) (hK : ∀ v : ℝ, |φ v| ≤ K)
  have hs2 : tsupport φ ⊆ Iio (2 * b) := fun (v : ℝ) (hv : v ∈ tsupport φ) =>
    lt_of_le_of_lt (hs hv).2 hβ
  rw [← dirPair_coordChange r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => G j z x)
    (fun (j : Fin m) (z : ℂ) => A j z x) (fun (j : Fin m) (z : ℂ) => Q j z x) c φ
    (fun (j : Fin m) (l : Fin (r j)) => hsx j (dirExp qs κ j l) φ hφ hs2)
    (fun (j : Fin m) (l : Fin (r j)) => lapPair_one_add (dirExp qs κ j l) (fun z : ℂ => A j z x)
      (fun z : ℂ => Q j z x) (hax j (dirExp qs κ j l)).1 (hax j (dirExp qs κ j l)).2 φ hφ)]
  exact hM φ hφ hs K hK

/-! ## Admissibility of the limit coordinates -/

/-- Almost surely every `z^{θ_{jl}} e^{G_j}` is admissible (`lemma52` with `noiseKernel` and
`noiseKernelBound`), so the pairing is linear on all tests. -/
theorem ae_admissible (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (hW : IsWhiteNoise μ (2 * m) W)
    (isReal : Fin m → Prop) (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (G : Fin m → ℂ → Ω → ℂ) (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (hGd : ∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re})
    (hGv : ∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG isReal W j z) :
    ∀ᵐ x ∂μ, ∀ (j : Fin m) (l : Fin (r j)),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (G j z x)) := by
  refine ae_all_iff.2 fun j : Fin m => ae_all_iff.2 fun l : Fin (r j) => ?_
  exact (lemma52 Ω μ inferInstance m W hW isReal j noiseKernel noiseKernelBound.1
    noiseKernelBound.2 (G j) (hGm j) (hGd j) (fun (z : ℂ) (hz : 0 < z.re) => hGv j z hz)
    (θ j l)).2

end Prop61

open Prop61 in
/-- **Proposition 6.1** (the form used in §7), assuming `NewCoordOsc`. -/
theorem proposition_6_1 (hnc : NewCoordOsc) : Proposition_6_1 := by
  intro (Ω : Type) _ (μ : Measure Ω) _ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (r : Fin m → ℕ) (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    hr hqs hθ (G : Fin m → ℂ → Ω → ℂ) hGm hGd hGv
  have hunb : ∀ᵐ x ∂μ, ∀ q : ℚ × ℚ × ℚ, 0 < (q.1 : ℝ) → (q.1 : ℝ) < q.2.1 →
      (q.2.1 : ℝ) < q.2.2 → (q.2.2 : ℝ) < 2 * q.1 →
      ∀ c : (j : Fin m) → Fin (r j) → ℂ, c ∈ coeffSpace isReal r → c ≠ 0 →
      ¬ ∃ M : ℝ, ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Icc (q.2.1 : ℝ) q.2.2 → ∀ K : ℝ,
        (∀ v : ℝ, |φ v| ≤ K) →
        |dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c φ| ≤
          M * K := by
    refine ae_all_iff.2 fun q : ℚ × ℚ × ℚ => ?_
    by_cases hq : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < q.2.1 ∧ (q.2.1 : ℝ) < q.2.2 ∧
      (q.2.2 : ℝ) < 2 * q.1
    · filter_upwards [ae_unbdd hnc Ω μ m W hW isReal r qs κ hr hqs hθ G hGm hGd hGv q.1 q.2.1
        q.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2] with (x : Ω) hx
      intro (_ : 0 < (q.1 : ℝ)) (_ : (q.1 : ℝ) < q.2.1) (_ : (q.2.1 : ℝ) < q.2.2)
        (_ : (q.2.2 : ℝ) < 2 * q.1)
      exact hx
    · refine Filter.Eventually.of_forall fun (x : Ω) (h1 : 0 < (q.1 : ℝ))
        (h2 : (q.1 : ℝ) < q.2.1) (h3 : (q.2.1 : ℝ) < q.2.2) (h4 : (q.2.2 : ℝ) < 2 * q.1) => ?_
      exact absurd ⟨h1, h2, h3, h4⟩ hq
  filter_upwards [hunb, ae_admissible Ω μ m W hW isReal r (dirExp qs κ) G hGm hGd hGv]
    with (x : Ω) hx hax
  intro (a : ℝ) (a' : ℝ) (ha : 0 < a) (haa' : a < a') (c : (j : Fin m) → Fin (r j) → ℂ)
    (hc : c ∈ coeffSpace isReal r) (hc0 : c ≠ 0)
  obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := exists_rat_triple a a' ha haa'
  exact both_signs
    (dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c)
    (dirPair_linear r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c hax)
    a a' q.2.1 q.2.2 h5 h6 (hx q h1 h2 h3 h4 c hc hc0)

end

end LocalSigns
