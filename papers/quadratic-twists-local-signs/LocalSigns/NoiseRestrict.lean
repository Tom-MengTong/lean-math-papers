import LocalSigns.Interfaces4a

/-!
# Restricting white noise to measurable sets

The versions on overlapping sets are compared using almost sure uniqueness.
Disjoint restrictions give independence and the tail zero-one law.
-/

set_option autoImplicit false

namespace LocalSigns

open Complex MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace NoiseRestrict

/-- `noiseSigma` is monotone in the set. -/
theorem noiseSigma_mono {Ω : Type} {K : ℕ} (W : Fin K → (ℝ → ℝ) → Ω → ℝ) {S T : Set ℝ}
    (h : S ⊆ T) : noiseSigma W S ≤ noiseSigma W T :=
  iSup_mono fun _ : Fin K => iSup_le fun f : {f : ℝ → ℝ //
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ S → f u = 0} =>
    le_iSup_of_le (⟨f.1, f.2.1, fun (u : ℝ) (hu : u ∉ T) => f.2.2 u fun hS : u ∈ S => hu (h hS)⟩ :
      {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ T → f u = 0})
      le_rfl

/-- `noiseSigma` lies below the ambient σ-algebra. -/
theorem noiseSigma_le {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {W : Fin K → (ℝ → ℝ) → Ω → ℝ} (hW : IsWhiteNoise μ K W) (S : Set ℝ) :
    noiseSigma W S ≤ mΩ :=
  iSup_le fun a : Fin K => iSup_le fun f : {f : ℝ → ℝ //
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ S → f u = 0} =>
    (hW.meas a f.1).comap_le

/-- The generators of `noiseSigma W S` are measurable for it. -/
theorem measurable_noiseSigma {Ω : Type} {K : ℕ} (W : Fin K → (ℝ → ℝ) → Ω → ℝ) (S : Set ℝ)
    (a : Fin K) (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hS : ∀ u : ℝ, u ∉ S → f u = 0) : Measurable[noiseSigma W S] (W a f) := by
  intro (s : Set ℝ) (hs : MeasurableSet s)
  have h1 : MeasurableSet[MeasurableSpace.comap (W a f) inferInstance] (W a f ⁻¹' s) :=
    ⟨s, hs, rfl⟩
  exact (le_iSup_of_le a (le_iSup_of_le (⟨f, hf, hS⟩ : {f : ℝ → ℝ //
    MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ S → f u = 0}) le_rfl) :
      MeasurableSpace.comap (W a f) inferInstance ≤ noiseSigma W S) _ h1

end NoiseRestrict

open NoiseRestrict

/-! ## Versions on a set -/

/-- **`NoiseGVersionOn`.** `NoiseGVersion` (round 3b) with `mS = noiseSigma W S` and the kernel
`S.indicator (k z)`: its real and imaginary parts vanish outside `S` and are square-integrable,
so their white-noise values generate part of `noiseSigma W S`. -/
theorem noiseGVersionOn : NoiseGVersionOn := by
  intro (Ω : Type) mΩ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (k : ℂ → ℝ → ℂ) (S : Set ℝ) hSm hkm hkd hkg
  have hmeas' : ∀ z : ℂ, 0 < z.re → Measurable (S.indicator (k z)) :=
    fun (z : ℂ) (hz : 0 < z.re) => (hkm z hz).indicator hSm
  have hdiff' : ∀ u : ℝ, 0 < u →
      DifferentiableOn ℂ (fun z : ℂ => S.indicator (k z) u) {z : ℂ | 0 < z.re} := by
    intro (u : ℝ) (hu : 0 < u)
    by_cases huS : u ∈ S
    · simpa [indicator_of_mem huS] using hkd u hu
    · simp [indicator_of_notMem huS]
  have hdom' : ∀ z : ℂ, 0 < z.re → ∃ r : ℝ, 0 < r ∧ ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      ∀ w ∈ Metric.ball z r, ∀ u : ℝ, 0 < u → ‖S.indicator (k w) u‖ ≤ g u := by
    intro (z : ℂ) (hz : 0 < z.re)
    obtain ⟨r, hr, g, hg, hb⟩ := hkg z hz
    exact ⟨r, hr, g, hg, fun (w : ℂ) (hw : w ∈ Metric.ball z r) (u : ℝ) (hu : 0 < u) =>
      (norm_indicator_le_norm_self (k w) u).trans (hb w hw u hu)⟩
  have hgen : ∀ z : ℂ, 0 < z.re → ∀ a : Fin (2 * m),
      ((a : ℕ) = 2 * (j : ℕ) ∨ (¬ isReal j ∧ (a : ℕ) = 2 * (j : ℕ) + 1)) →
      Measurable[noiseSigma W S] (W a (fun u : ℝ => (S.indicator (k z) u).re)) ∧
        Measurable[noiseSigma W S] (W a (fun u : ℝ => (S.indicator (k z) u).im)) := by
    intro (z : ℂ) (hz : 0 < z.re) (a : Fin (2 * m)) _
    obtain ⟨r, hr, g, hg, hb⟩ := hdom' z hz
    have hbd : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ‖S.indicator (k z) u‖ ≤ ‖g u‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with (u : ℝ) (hu : u ∈ Ioi (0 : ℝ))
      exact (hb z (Metric.mem_ball_self hr) u hu).trans (le_abs_self _)
    have hL : MemLp (S.indicator (k z)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      hg.of_le (hmeas' z hz).aestronglyMeasurable hbd
    constructor
    · refine measurable_noiseSigma W S a _ hL.re fun (u : ℝ) (hu : u ∉ S) => ?_
      simp [indicator_of_notMem hu]
    · refine measurable_noiseSigma W S a _ hL.im fun (u : ℝ) (hu : u ∉ S) => ?_
      simp [indicator_of_notMem hu]
  exact noiseGVersion Ω μ hμ m W hW isReal j (fun z : ℂ => S.indicator (k z)) hmeas' hdiff' hdom'
    (noiseSigma W S) (noiseSigma_le hW S) hgen

/-- **`VersionUnique`.** Equal almost surely on a countable dense subset of `U`, then equal on
`U` by continuity. No measurability is needed. -/
theorem versionUnique : VersionUnique := by
  intro (Ω : Type) _ (μ : Measure Ω) (U : Set ℂ) _ (G : ℂ → Ω → ℂ) (G' : ℂ → Ω → ℂ) hG hG' heq
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense U
  have : Countable D := hDc.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ d : D, G d.1.1 x = G' d.1.1 x :=
    (ae_all_iff (ι := D)).2 fun d : D => heq d.1.1 d.1.2
  filter_upwards [hG, hG', hall] with (x : Ω) hx hx' hd (z : ℂ) (hz : z ∈ U)
  have hc : Continuous (fun w : U => G w.1 x) := hx.domRestrict
  have hc' : Continuous (fun w : U => G' w.1 x) := hx'.domRestrict
  have h1 := congrFun (hc.ext_on hDd hc' (fun (w : U) (hw : w ∈ D) => hd ⟨w, hw⟩)) ⟨z, hz⟩
  simpa using h1

/-! ## Linearity of the noise up to null sets -/

namespace NoiseRestrict

section Linearity

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- The value of a white noise on a kernel vanishing almost everywhere on `(0,∞)` vanishes almost
surely (its law is `gaussianReal 0 0 = dirac 0`). -/
theorem W_ae_zero (hW : IsWhiteNoise μ K W) (a : Fin K) (h : ℝ → ℝ)
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ))))
    (h0 : h =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) : W a h =ᵐ[μ] 0 := by
  have hlaw := WhiteNoise.hasLaw_W hW a h hh
  have hint : ∫ u in Ioi (0 : ℝ), h u * h u = 0 := by
    have h1 : (fun u : ℝ => h u * h u) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ : ℝ => (0 : ℝ) :=
      h0.mono fun (u : ℝ) (hu : h u = (0 : ℝ → ℝ) u) => by simp [hu]
    rw [integral_congr_ae h1]
    simp
  rw [hint, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  have h2 : ∀ᵐ y ∂(μ.map (W a h)), y = (0 : ℝ) := by
    rw [hlaw.map_eq, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  filter_upwards [ae_of_ae_map hlaw.aemeasurable h2] with (x : Ω) (hx : W a h x = 0)
  exact hx

/-- The value of a white noise only depends on the almost-everywhere class of the kernel on
`(0,∞)`. -/
theorem W_congr_ae (hW : IsWhiteNoise μ K W) (a : Fin K) (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    (hfg : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) : W a f =ᵐ[μ] W a g := by
  have hlin := WhiteNoise.ae_linear hW a f g (-1) hf hg
  have hz := W_ae_zero hW a (fun u : ℝ => f u + (-1) * g u) (hf.add (hg.const_mul (-1)))
    (hfg.mono fun (u : ℝ) (hu : f u = g u) => by simp [hu])
  filter_upwards [hlin, hz] with (x : Ω) h1 h2
  have h3 : W a (fun u : ℝ => f u + (-1) * g u) x = 0 := h2
  rw [h3] at h1
  linarith

/-- Almost sure linearity with three kernels. -/
theorem W_add_sub (hW : IsWhiteNoise μ K W) (a : Fin K) (f₁ f₂ f₃ : ℝ → ℝ)
    (h₁ : MemLp f₁ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h₂ : MemLp f₂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h₃ : MemLp f₃ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    W a (fun u : ℝ => f₁ u + f₂ u - f₃ u) =ᵐ[μ]
      fun x : Ω => W a f₁ x + W a f₂ x - W a f₃ x := by
  have hf : MemLp (fun u : ℝ => f₁ u + f₂ u - f₃ u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (h₁.add h₂).sub h₃
  have h := WhiteNoise.sum_ae_eq_zero hW a ![1, -1, -1, 1]
    ![fun u : ℝ => f₁ u + f₂ u - f₃ u, f₁, f₂, f₃]
    (by intro (i : Fin 4); fin_cases i <;> simpa)
    (by intro (u : ℝ); simp [Fin.sum_univ_four]; ring)
  filter_upwards [h] with (x : Ω) hx
  simp [Fin.sum_univ_four] at hx
  linarith

/-- Complex white-noise integrals are almost surely linear in the almost-everywhere class of the
kernel. -/
theorem cW_add_sub (hW : IsWhiteNoise μ K W) (a : Fin K) (k k₁ k₂ k₃ : ℝ → ℂ)
    (h₁ : MemLp k₁ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h₂ : MemLp k₂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h₃ : MemLp k₃ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hk : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), k u = k₁ u + k₂ u - k₃ u) :
    cW W a k =ᵐ[μ] fun x : Ω => cW W a k₁ x + cW W a k₂ x - cW W a k₃ x := by
  have hre : (fun u : ℝ => (k u).re) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u : ℝ => (k₁ u).re + (k₂ u).re - (k₃ u).re :=
    hk.mono fun (u : ℝ) (hu : k u = k₁ u + k₂ u - k₃ u) => by simp [hu]
  have him : (fun u : ℝ => (k u).im) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u : ℝ => (k₁ u).im + (k₂ u).im - (k₃ u).im :=
    hk.mono fun (u : ℝ) (hu : k u = k₁ u + k₂ u - k₃ u) => by simp [hu]
  have hLre : MemLp (fun u : ℝ => (k₁ u).re + (k₂ u).re - (k₃ u).re) 2
      (volume.restrict (Ioi (0 : ℝ))) := (h₁.re.add h₂.re).sub h₃.re
  have hLim : MemLp (fun u : ℝ => (k₁ u).im + (k₂ u).im - (k₃ u).im) 2
      (volume.restrict (Ioi (0 : ℝ))) := (h₁.im.add h₂.im).sub h₃.im
  have e1 := W_congr_ae hW a _ _ (hLre.ae_eq hre.symm) hLre hre
  have e2 := W_congr_ae hW a _ _ (hLim.ae_eq him.symm) hLim him
  have e3 := W_add_sub (μ := μ) hW a (fun u : ℝ => (k₁ u).re) (fun u : ℝ => (k₂ u).re)
    (fun u : ℝ => (k₃ u).re) h₁.re h₂.re h₃.re
  have e4 := W_add_sub (μ := μ) hW a (fun u : ℝ => (k₁ u).im) (fun u : ℝ => (k₂ u).im)
    (fun u : ℝ => (k₃ u).im) h₁.im h₂.im h₃.im
  filter_upwards [e1, e2, e3, e4] with (x : Ω) x1 x2 x3 x4
  simp only [cW]
  rw [x1, x2, x3, x4]
  push_cast
  ring

/-- The conjugate kernel gives the conjugate white-noise integral, almost surely. -/
theorem cW_conj (hW : IsWhiteNoise μ K W) (a : Fin K) (k : ℝ → ℂ)
    (hk : MemLp k 2 (volume.restrict (Ioi (0 : ℝ)))) :
    cW W a (fun u : ℝ => (starRingEnd ℂ) (k u)) =ᵐ[μ]
      fun x : Ω => (starRingEnd ℂ) (cW W a k x) := by
  have e := WhiteNoise.ae_smul hW a (fun u : ℝ => (k u).im) (-1) hk.im
  have hfun : (fun u : ℝ => ((starRingEnd ℂ) (k u)).im) = fun u : ℝ => (-1) * (k u).im := by
    funext (u : ℝ)
    simp
  filter_upwards [e] with (x : Ω) hx
  simp only [cW, Complex.conj_re, hfun, hx]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end Linearity

section NoiseGval

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
  {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}

/-- `noiseGval` is almost surely linear in the almost-everywhere class of the kernel. -/
theorem noiseGval_add_sub (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m)
    (k k₁ k₂ k₃ : ℝ → ℂ)
    (h₁ : MemLp k₁ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h₂ : MemLp k₂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h₃ : MemLp k₃ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hk : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), k u = k₁ u + k₂ u - k₃ u) :
    noiseGval isReal W j k =ᵐ[μ] fun x : Ω =>
      noiseGval isReal W j k₁ x + noiseGval isReal W j k₂ x - noiseGval isReal W j k₃ x := by
  have hA := cW_add_sub (μ := μ) hW ⟨2 * j, by omega⟩ k k₁ k₂ k₃ h₁ h₂ h₃ hk
  have hB := cW_add_sub (μ := μ) hW ⟨2 * j + 1, by omega⟩ k k₁ k₂ k₃ h₁ h₂ h₃ hk
  filter_upwards [hA, hB] with (x : Ω) hxA hxB
  unfold noiseGval
  split_ifs
  · exact hxA
  · rw [hxA, hxB]
    ring

end NoiseGval

end NoiseRestrict

/-! ## Additivity and realness of versions -/

/-- **`VersionAdditive`.** For each `z`, the noise is almost surely linear in the
almost-everywhere class of the kernel (`NoiseRestrict.noiseGval_add_sub`); `versionUnique` then
gives the identity for all `z` at once. -/
theorem versionAdditive : VersionAdditive := by
  intro (Ω : Type) _ (μ : Measure Ω) _ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (k : ℂ → ℝ → ℂ) (k₁ : ℂ → ℝ → ℂ) (k₂ : ℂ → ℝ → ℂ)
    (k₃ : ℂ → ℝ → ℂ) hL hk (G : ℂ → Ω → ℂ) (G₁ : ℂ → Ω → ℂ) (G₂ : ℂ → Ω → ℂ)
    (G₃ : ℂ → Ω → ℂ) hG hG₁ hG₂ hG₃ hGk hGk₁ hGk₂ hGk₃
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ∀ᵐ x ∂μ, ContinuousOn (fun z : ℂ => G₁ z x + G₂ z x - G₃ z x)
      {z : ℂ | 0 < z.re} := by
    filter_upwards [hG₁, hG₂, hG₃] with (x : Ω) h1 h2 h3
    exact (h1.add h2).sub h3
  have hpt : ∀ z ∈ {z : ℂ | 0 < z.re},
      G z =ᵐ[μ] (fun (w : ℂ) (x : Ω) => G₁ w x + G₂ w x - G₃ w x) z := by
    intro (z : ℂ) (hz : 0 < z.re)
    obtain ⟨h1, h2, h3⟩ := hL z hz
    filter_upwards [hGk z hz, hGk₁ z hz, hGk₂ z hz, hGk₃ z hz,
      NoiseRestrict.noiseGval_add_sub (μ := μ) hW isReal j (k z) (k₁ z) (k₂ z) (k₃ z) h1 h2 h3
        (hk z hz)] with (x : Ω) e e1 e2 e3 e4
    rw [e, e4, e1, e2, e3]
  have h := versionUnique Ω μ {z : ℂ | 0 < z.re} hU G
    (fun (w : ℂ) (x : Ω) => G₁ w x + G₂ w x - G₃ w x) hG hcont hpt
  filter_upwards [h] with (x : Ω) hx (z : ℂ) (hz : 0 < z.re)
  exact hx z hz

/-- **`RealIndexConj`.** At a real index `noiseGval` is `cW`, and the conjugate kernel gives the
conjugate integral almost surely (`NoiseRestrict.cW_conj`); `versionUnique`, applied to `G` and
`z ↦ conj (G z̄)`, gives the identity for all `z` at once. -/
theorem realIndexConj : RealIndexConj := by
  intro (Ω : Type) _ (μ : Measure Ω) _ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) hj (k : ℂ → ℝ → ℂ) hL hconj (G : ℂ → Ω → ℂ) hG hGk
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ∀ᵐ x ∂μ, ContinuousOn (fun z : ℂ => (starRingEnd ℂ) (G ((starRingEnd ℂ) z) x))
      {z : ℂ | 0 < z.re} := by
    filter_upwards [hG] with (x : Ω) hx
    have hmaps : MapsTo (fun z : ℂ => (starRingEnd ℂ) z) {z : ℂ | 0 < z.re} {z : ℂ | 0 < z.re} :=
      fun (z : ℂ) (hz : 0 < z.re) => by simpa using hz
    exact Complex.continuous_conj.comp_continuousOn
      (hx.comp Complex.continuous_conj.continuousOn hmaps)
  have hpt : ∀ z ∈ {z : ℂ | 0 < z.re},
      G z =ᵐ[μ] (fun (w : ℂ) (x : Ω) => (starRingEnd ℂ) (G ((starRingEnd ℂ) w) x)) z := by
    intro (z : ℂ) (hz : 0 < z.re)
    have hz' : 0 < ((starRingEnd ℂ) z).re := by simpa using hz
    have hk' : k ((starRingEnd ℂ) z) = fun u : ℝ => (starRingEnd ℂ) (k z u) :=
      funext fun u : ℝ => hconj z hz u
    have e := NoiseRestrict.cW_conj (μ := μ) hW ⟨2 * j, by omega⟩ (k z) (hL z hz)
    filter_upwards [hGk z hz, hGk ((starRingEnd ℂ) z) hz', e] with (x : Ω) e1 e2 e3
    simp only [noiseGval, hj, ite_true] at e1 e2
    show G z x = (starRingEnd ℂ) (G ((starRingEnd ℂ) z) x)
    rw [e2, hk', e3, e1, Complex.conj_conj]
  have h := versionUnique Ω μ {z : ℂ | 0 < z.re} hU G
    (fun (w : ℂ) (x : Ω) => (starRingEnd ℂ) (G ((starRingEnd ℂ) w) x)) hG hcont hpt
  filter_upwards [h] with (x : Ω) hx (z : ℂ) (hz : 0 < z.re)
  have hz' : 0 < ((starRingEnd ℂ) z).re := by simpa using hz
  have h1 := hx ((starRingEnd ℂ) z) hz'
  simp only [Complex.conj_conj] at h1
  exact h1

/-! ## Independence -/

/-- **`NoiseSigmaIndep`.** The generators of `noiseSigma W (S i)` are values on square-integrable
functions vanishing outside `S i`; two such functions for `i ≠ k` have pointwise product `0`, so
the values are uncorrelated (different noises are uncorrelated anyway). The joint family is a
Gaussian process, and mathlib's `IsGaussianProcess.iIndepFun_of_covariance_eq_zero` gives the
independence. -/
theorem noiseSigmaIndep : NoiseSigmaIndep := by
  intro (Ω : Type) _ (μ : Measure Ω) (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ) hW (S : ℕ → Set ℝ) hS
  have hP := WhiteNoise.isProbabilityMeasure_of_isWhiteNoise hW
  have hGP := WhiteNoise.isGaussianProcess_W hW
  let T : ℕ → Type := fun i : ℕ => Fin K × {f : ℝ → ℝ //
    MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ S i → f u = 0}
  let φ : (Σ i : ℕ, T i) → Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))} :=
    fun p : (Σ i : ℕ, T i) => (p.2.1, ⟨p.2.2.1, p.2.2.2.1⟩)
  let X : (i : ℕ) → T i → Ω → ℝ := fun (i : ℕ) (p : T i) => W p.1 p.2.1
  have h1 : IsGaussianProcess (fun (p : Σ i : ℕ, T i) (ω : Ω) => X p.1 p.2 ω) μ :=
    hGP.comp_right φ
  have hcov : ∀ i k : ℕ, i ≠ k → ∀ (s₁ : T i) (s₂ : T k), cov[X i s₁, X k s₂; μ] = 0 := by
    intro (i : ℕ) (k : ℕ) (hik : i ≠ k) (s₁ : T i) (s₂ : T k)
    have h0 : (fun u : ℝ => s₁.2.1 u * s₂.2.1 u) = fun _ : ℝ => (0 : ℝ) := by
      funext (u : ℝ)
      by_cases hu : u ∈ S i
      · have hu' : u ∉ S k := fun hk : u ∈ S k => Set.disjoint_left.1 (hS hik) hu hk
        rw [s₂.2.2.2 u hu', mul_zero]
      · rw [s₁.2.2.2 u hu, zero_mul]
    simp only [X]
    rw [WhiteNoise.covariance_W hW _ _ _ _ s₁.2.2.1 s₂.2.2.1, h0]
    simp
  have h3 := h1.iIndepFun_of_covariance_eq_zero
    (fun (i : ℕ) (p : T i) => (hW.meas p.1 p.2.1).aemeasurable) hcov
  rw [iIndepFun_iff_iIndep] at h3
  have key : (fun i : ℕ => noiseSigma W (S i)) = fun i : ℕ =>
      MeasurableSpace.comap (fun (ω : Ω) (s : T i) => X i s ω) MeasurableSpace.pi := by
    funext (i : ℕ)
    symm
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_prod]
    congr 1
    funext (a : Fin K)
    congr 1
    funext (f : {f : ℝ → ℝ //
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ S i → f u = 0})
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [key]
  exact h3

/-! ## The zero-one law -/

namespace NoiseRestrict

/-- Sets that agree almost surely with an `m`-measurable set form a σ-algebra. -/
@[reducible] def aeClosure {Ω : Type} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (μ : Measure[mΩ] Ω) : MeasurableSpace Ω where
  MeasurableSet' (s : Set Ω) := ∃ t : Set Ω, MeasurableSet[m] t ∧ s =ᵐ[μ] t
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, EventuallyEqSet.rfl⟩
  measurableSet_compl := fun (s : Set Ω) (hs : ∃ t : Set Ω, MeasurableSet[m] t ∧ s =ᵐ[μ] t) => by
    obtain ⟨t, ht, hst⟩ := hs
    exact ⟨tᶜ, ht.compl, hst.compl⟩
  measurableSet_iUnion := fun (f : ℕ → Set Ω)
      (hf : ∀ i : ℕ, ∃ t : Set Ω, MeasurableSet[m] t ∧ f i =ᵐ[μ] t) => by
    choose t ht hft using hf
    exact ⟨⋃ i : ℕ, t i, MeasurableSet.iUnion ht, EventuallyEqSet.countable_iUnion hft⟩

/-- A function almost surely equal to an `m`-measurable one is measurable for `aeClosure m μ`. -/
theorem measurable_aeClosure {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {m : MeasurableSpace Ω} (X Y : Ω → ℝ) (hY : Measurable[m] Y) (h : X =ᵐ[μ] Y) :
    Measurable[aeClosure m μ] X := by
  intro (B : Set ℝ) (hB : MeasurableSet B)
  exact ⟨Y ⁻¹' B, hY hB, h.preimage B⟩

section Tail

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
  {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- Noise on two disjoint sets is independent (`noiseSigmaIndep` with two nonempty pieces). -/
theorem indep_of_disjoint (hW : IsWhiteNoise μ K W) {A B : Set ℝ} (hAB : Disjoint A B) :
    Indep (noiseSigma W A) (noiseSigma W B) μ := by
  let S : ℕ → Set ℝ := fun i : ℕ => if i = 0 then A else if i = 1 then B else ∅
  have hS : Pairwise (fun i k : ℕ => Disjoint (S i) (S k)) := by
    intro (i : ℕ) (k : ℕ) (hik : i ≠ k)
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases i <;> interval_cases k <;> simp_all [S, hAB.symm]
      · simp [S, show k ≠ 0 by omega, show k ≠ 1 by omega]
    · simp [S, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have h := (noiseSigmaIndep Ω μ K W hW S hS).indep (show (0 : ℕ) ≠ 1 by norm_num)
  have e0 : S 0 = A := by simp [S]
  have e1 : S 1 = B := by simp [S]
  rw [e0, e1] at h
  exact h

/-- The `L²` norm of a white-noise value: `‖W a g‖₂ = (∫_0^∞ g²)^{1/2}`. -/
theorem eLpNorm_W (hW : IsWhiteNoise μ K W) (a : Fin K) (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    eLpNorm (W a g) 2 μ = ENNReal.ofReal ((∫ u in Ioi (0 : ℝ), g u * g u) ^ (2⁻¹ : ℝ)) := by
  rw [(WhiteNoise.memLp_W hW a g hg).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top]
  have h1 : ∀ x : Ω, ‖W a g x‖ ^ ((2 : ℝ≥0∞).toReal) = W a g x * W a g x := by
    intro (x : Ω)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  simp_rw [h1]
  rw [WhiteNoise.integral_W_mul hW a a g g hg hg, ite_eq_left rfl, ENNReal.toReal_ofNat]

/-- Every white-noise value is almost surely equal to a function measurable for the join of the
noise σ-algebras on `[c n, ∞)`, when `c n → 0`: it is the `L²` limit of the values on the
truncated kernels `f 1_{[c n, ∞)}`, and a subsequence converges almost surely. -/
theorem exists_measurable_iSup_ae_eq (hW : IsWhiteNoise μ K W) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (a : Fin K) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∃ Y : Ω → ℝ, Measurable[⨆ n : ℕ, noiseSigma W (Ici (c n))] Y ∧ W a f =ᵐ[μ] Y := by
  have hP := WhiteNoise.isProbabilityMeasure_of_isWhiteNoise hW
  let fn : ℕ → ℝ → ℝ := fun n : ℕ => (Ici (c n)).indicator f
  have hfn : ∀ n : ℕ, MemLp (fn n) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun n : ℕ => hf.indicator measurableSet_Ici.nullMeasurableSet
  have hmeas : ∀ n : ℕ, Measurable[⨆ n : ℕ, noiseSigma W (Ici (c n))] (W a (fn n)) := by
    intro (n : ℕ)
    exact (measurable_noiseSigma W (Ici (c n)) a (fn n) (hfn n)
      (fun (u : ℝ) (hu : u ∉ Ici (c n)) => indicator_of_notMem hu f)).mono
      (le_iSup (fun n : ℕ => noiseSigma W (Ici (c n))) n) le_rfl
  let gn : ℕ → ℝ → ℝ := fun (n : ℕ) (u : ℝ) => fn n u + (-1) * f u
  have hgn : ∀ n : ℕ, MemLp (gn n) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun n : ℕ => (hfn n).add (hf.const_mul (-1))
  have hnorm : ∀ n : ℕ, eLpNorm (W a (fn n) - W a f) 2 μ =
      ENNReal.ofReal ((∫ u in Ioi (0 : ℝ), gn n u * gn n u) ^ (2⁻¹ : ℝ)) := by
    intro (n : ℕ)
    have e : (W a (fn n) - W a f) =ᵐ[μ] W a (gn n) := by
      filter_upwards [WhiteNoise.ae_linear hW a (fn n) f (-1) (hfn n) hf] with (x : Ω) hx
      rw [Pi.sub_apply, hx]
      ring
    rw [eLpNorm_congr_ae e, eLpNorm_W hW a (gn n) (hgn n)]
  have hpt : ∀ (n : ℕ) (u : ℝ), gn n u * gn n u = if c n ≤ u then 0 else f u * f u := by
    intro (n : ℕ) (u : ℝ)
    by_cases hu : c n ≤ u
    · have hu' : u ∈ Ici (c n) := hu
      simp only [gn, fn, indicator_of_mem hu', hu, ite_true]
      ring
    · have hu' : u ∉ Ici (c n) := hu
      simp only [gn, fn, indicator_of_notMem hu', hu, ite_false]
      ring
  have hconv : Tendsto (fun n : ℕ => ∫ u in Ioi (0 : ℝ), gn n u * gn n u) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun (n : ℕ) (u : ℝ) => gn n u * gn n u) (f := fun _ : ℝ => (0 : ℝ))
      (fun u : ℝ => f u * f u)
      (fun n : ℕ => ((hgn n).integrable_mul (hgn n)).aestronglyMeasurable)
      (hf.integrable_mul hf)
      (fun n : ℕ => ae_of_all _ fun u : ℝ => by
        rw [hpt n u]
        split_ifs
        · simp [mul_self_nonneg (f u)]
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg (f u))])
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with (u : ℝ) (hu : u ∈ Ioi (0 : ℝ))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hc.eventually (gt_mem_nhds hu)] with (n : ℕ) (hn : c n < u)
        rw [hpt n u, ite_eq_left hn.le])
    simpa using h
  have hL2 : Tendsto (fun n : ℕ => eLpNorm (W a (fn n) - W a f) 2 μ) atTop (𝓝 0) := by
    simp_rw [hnorm]
    have h0 : Tendsto (fun n : ℕ => (∫ u in Ioi (0 : ℝ), gn n u * gn n u) ^ (2⁻¹ : ℝ)) atTop
        (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (2⁻¹ : ℝ) (Or.inr (by norm_num))).tendsto.comp
        hconv
      rw [Real.zero_rpow (by norm_num)] at h
      exact h
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at h
    exact h
  have hTM : TendstoInMeasure μ (fun n : ℕ => W a (fn n)) atTop (W a f) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2
  obtain ⟨ns, -, hns⟩ := hTM.exists_seq_tendsto_ae
  refine ⟨fun x : Ω => limsup (fun i : ℕ => W a (fn (ns i)) x) atTop,
    Measurable.limsup fun i : ℕ => hmeas (ns i), ?_⟩
  filter_upwards [hns] with (x : Ω) hx
  exact hx.limsup_eq.symm

end Tail

end NoiseRestrict

/-- **`TailZeroOne`.** Let `𝓗_n` be the noise σ-algebra on `[b 2^{-n}, ∞)`. By
`noiseSigmaIndep`, `E'_n` is independent of `𝓗_n`; as `E =ᵐ E'_n`, the event `E'_0` is
independent of `𝓗_n`, hence of the increasing join `𝓗_∞`. Each generator of the noise σ-algebra
on `(0, b)` is the `L²` limit of values on kernels supported in `[b 2^{-n}, ∞)`, so `E'_0` agrees
almost surely with a set of `𝓗_∞`; therefore `μ E = μ E ^ 2`. -/
theorem tailZeroOne : TailZeroOne := by
  intro (Ω : Type) mΩ (μ : Measure Ω) (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ) hW (b : ℝ) hb
    (E : Set Ω) hE
  have hP := WhiteNoise.isProbabilityMeasure_of_isWhiteNoise hW
  choose E' hE'm hEE' using hE
  let c : ℕ → ℝ := fun n : ℕ => b / 2 ^ n
  have hc : Tendsto c atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  let H : ℕ → MeasurableSpace Ω := fun n : ℕ => noiseSigma W (Ici (c n))
  have hHle : ∀ n : ℕ, H n ≤ mΩ := fun n : ℕ => NoiseRestrict.noiseSigma_le hW _
  have hHmono : Monotone H := by
    intro (n : ℕ) (n' : ℕ) (hnn' : n ≤ n')
    apply NoiseRestrict.noiseSigma_mono
    apply Ici_subset_Ici.2
    exact div_le_div_of_nonneg_left hb.le (by positivity) (pow_le_pow_right₀ one_le_two hnn')
  have h0n : ∀ n : ℕ, E' 0 =ᵐ[μ] E' n := fun n : ℕ => (hEE' 0).symm.trans (hEE' n)
  have hE'0 : MeasurableSet[mΩ] (E' 0) := NoiseRestrict.noiseSigma_le hW _ _ (hE'm 0)
  have hgen : MeasurableSpace.generateFrom {E' 0} ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun (t : Set Ω) (ht : t ∈ ({E' 0} : Set (Set Ω))) => by
      rw [Set.mem_singleton_iff.1 ht]
      exact hE'0
  have hind : ∀ n : ℕ, Indep (H n) (MeasurableSpace.generateFrom {E' 0}) μ := by
    intro (n : ℕ)
    refine IndepSets.indep (hHle n) hgen (@MeasurableSpace.isPiSystem_measurableSet Ω (H n))
      (IsPiSystem.singleton (E' 0)) (@MeasurableSpace.generateFrom_measurableSet Ω (H n)).symm
      rfl ?_
    rw [IndepSets_iff]
    intro (t1 : Set Ω) (t2 : Set Ω) (ht1 : MeasurableSet[H n] t1)
      (ht2 : t2 ∈ ({E' 0} : Set (Set Ω)))
    rw [Set.mem_singleton_iff.1 ht2]
    have hdisj : Disjoint (Ioo 0 (b / 2 ^ n)) (Ici (c n)) := by
      rw [Set.disjoint_left]
      intro (u : ℝ) (hu : u ∈ Ioo 0 (b / 2 ^ n)) (hu' : u ∈ Ici (c n))
      exact absurd hu.2 (not_lt.2 hu')
    have hi := (Indep_iff _ _ μ).1 (NoiseRestrict.indep_of_disjoint hW hdisj) (E' n) t1
      (hE'm n) ht1
    calc μ (t1 ∩ E' 0) = μ (E' n ∩ t1) := by
          rw [inter_comm]
          exact measure_congr ((h0n n).inter EventuallyEqSet.rfl)
      _ = μ (E' n) * μ t1 := hi
      _ = μ t1 * μ (E' 0) := by rw [mul_comm, measure_congr (h0n n)]
  have hsup := indep_iSup_of_directed_le hind hHle hgen hHmono.directed_le
  have hcl : noiseSigma W (Ioo 0 (b / 2 ^ 0)) ≤ NoiseRestrict.aeClosure (⨆ n : ℕ, H n) μ := by
    refine iSup_le fun a : Fin K => iSup_le fun f : {f : ℝ → ℝ //
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ u : ℝ, u ∉ Ioo 0 (b / 2 ^ 0) → f u = 0} => ?_
    obtain ⟨Y, hY, hWY⟩ := NoiseRestrict.exists_measurable_iSup_ae_eq hW c hc a f.1 f.2.1
    exact (NoiseRestrict.measurable_aeClosure (W a f.1) Y hY hWY).comap_le
  obtain ⟨E'', hE''m, hE''⟩ := hcl _ (hE'm 0)
  have hi := (Indep_iff _ _ μ).1 hsup E'' (E' 0) hE''m
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  have e1 : μ (E'' ∩ E' 0) = μ (E' 0) := by
    rw [measure_congr (hE''.symm.inter EventuallyEqSet.rfl), inter_self]
  have e2 : μ E'' = μ (E' 0) := measure_congr hE''.symm
  rw [e1, e2] at hi
  rw [measure_congr (hEE' 0)]
  by_cases hp : μ (E' 0) = 0
  · exact Or.inl hp
  · exact Or.inr ((ENNReal.mul_eq_left hp (measure_ne_top μ _)).1 hi.symm)

end

end LocalSigns
