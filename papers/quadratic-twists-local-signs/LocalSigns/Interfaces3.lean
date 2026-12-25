import LocalSigns.Stage2

/-!
# Interfaces for round 3a of stage 3: white noise, analytic versions, CLT, covariances

Stage 3 of the formalization of the paper. Definitions used in
stages 3–5, and the targets of round 3a, proved in separate files:

* `WhiteNoise.lean`: `WhiteNoiseExists`, `WhiteNoiseGaussianProcess`, `WhiteNoiseIndep`;
* `AnalyticVersion.lean`: `AnalyticVersion` (analytic versions of white-noise integrals of
  holomorphic kernel families);
* `CharSumCLT.lean`: `CharSumCLT` (central limit theorem for `∑_p v_p χ_D(p)` under (4.1));
* `NoiseCov.lean`: `NoiseCovFormula`, `NoiseKernelBound`, `ArithCovariance` ((5.5)),
  `DerivSecondMoment`.

Limit statements under auxiliary weights quantify over any family of weights satisfying (4.1)
for large `X` (`Lemma_4_1` only asserts that some such weight exists). Every bound variable has
an explicit type.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## White noise -/

/-- `K` independent real white noises on `(0,∞)` with Lebesgue control measure: for
square-integrable `f i` on `(0,∞)`, the sum `∑ W (a i) (f i)` is a centered Gaussian with
variance `∑_{i,k} δ_{a i, a k} ∫_0^∞ f i f k`. (Linearity, and independence of distinct noises,
follow.) -/
structure IsWhiteNoise {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ)
    (W : Fin K → (ℝ → ℝ) → Ω → ℝ) : Prop where
  meas : ∀ (a : Fin K) (f : ℝ → ℝ), Measurable (W a f)
  gauss : ∀ (n : ℕ) (as : Fin n → Fin K) (fs : Fin n → ℝ → ℝ),
    (∀ i : Fin n, MemLp (fs i) 2 (volume.restrict (Ioi (0 : ℝ)))) →
    HasLaw (fun x : Ω => ∑ i, W (as i) (fs i) x)
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ k,
        if as i = as k then ∫ u in Ioi (0 : ℝ), fs i u * fs k u else 0))) μ

/-- The white-noise integral of a complex kernel: `W(Re k) + i W(Im k)`. -/
def cW {Ω : Type} {K : ℕ} (W : Fin K → (ℝ → ℝ) → Ω → ℝ) (a : Fin K) (k : ℝ → ℂ) (x : Ω) : ℂ :=
  (W a (fun u : ℝ => (k u).re) x : ℂ) + I * (W a (fun u : ℝ => (k u).im) x : ℂ)

/-- The kernel of (5.1): `k_z(u) = (e^{-zu} - e^{-u}) / √u`. -/
def noiseKernel (z : ℂ) (u : ℝ) : ℂ :=
  (Complex.exp (-(z * (u : ℂ))) - Complex.exp (-(u : ℂ))) / (Real.sqrt u : ℂ)

/-- `𝒢_j(z)` of (5.1), built from the noises `2j` and `2j+1`: `W_{2j}(k_z)` at a real index,
`(W_{2j}(k_z) + i W_{2j+1}(k_z)) / √2` at a complex index. This is the process defined pointwise
in `z`, determined only almost surely for each `z`; statements about paths (Lemma 5.2, the limit
of Proposition 5.1) use the version given by `AnalyticVersion`. -/
def noiseG {Ω : Type} {m : ℕ} (isReal : Fin m → Prop) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ)
    (j : Fin m) (z : ℂ) (x : Ω) : ℂ :=
  if isReal j then cW W ⟨2 * j, by omega⟩ (noiseKernel z) x
  else (cW W ⟨2 * j, by omega⟩ (noiseKernel z) x +
      I * cW W ⟨2 * j + 1, by omega⟩ (noiseKernel z) x) / (Real.sqrt 2 : ℂ)

/-- **Round 3a, `WhiteNoise.lean`.** For every `K` there are a probability space and `K`
independent white noises on it. -/
def WhiteNoiseExists : Prop :=
  ∀ K : ℕ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ W : Fin K → (ℝ → ℝ) → Ω → ℝ, IsWhiteNoise μ K W

/-- **Round 3a, `WhiteNoise.lean`.** A white noise is a Gaussian process indexed by
(noise, square-integrable function), almost surely linear, with the covariances
`cov[W a f, W b g] = δ_{ab} ∫ f g`. -/
def WhiteNoiseGaussianProcess : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ),
    IsWhiteNoise μ K W →
    IsGaussianProcess
      (fun (p : Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))}) => W p.1 p.2.1) μ ∧
    (∀ (a : Fin K) (f g : ℝ → ℝ) (c : ℝ), MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) →
      MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) →
      W a (fun u : ℝ => f u + c * g u) =ᵐ[μ] fun x : Ω => W a f x + c * W a g x) ∧
    (∀ (a b : Fin K) (f g : ℝ → ℝ), MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) →
      MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) →
      cov[W a f, W b g; μ] = if a = b then ∫ u in Ioi (0 : ℝ), f u * g u else 0)

/-- **Round 3a, `WhiteNoise.lean`.** Families of white-noise values with orthogonal kernels
(on the same noise) generate independent σ-algebras; e.g. the past and the future of the noise
at a time `l`. -/
def WhiteNoiseIndep : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ),
    IsWhiteNoise μ K W → ∀ (S T : Set (Fin K × (ℝ → ℝ))),
    (∀ p ∈ S, MemLp p.2 2 (volume.restrict (Ioi (0 : ℝ)))) →
    (∀ q ∈ T, MemLp q.2 2 (volume.restrict (Ioi (0 : ℝ)))) →
    (∀ p ∈ S, ∀ q ∈ T, p.1 = q.1 → ∫ u in Ioi (0 : ℝ), p.2 u * q.2 u = 0) →
    Indep (⨆ p ∈ S, MeasurableSpace.comap (W p.1 p.2) inferInstance)
      (⨆ q ∈ T, MeasurableSpace.comap (W q.1 q.2) inferInstance) μ

/-- **Round 3a, `AnalyticVersion.lean`.** Let `k z u` be holomorphic in `z` on an open set `U`
for each `u > 0`, measurable in `u`, and locally dominated on `U` by a function in
`L²(0,∞)`. Let `m` be a sub-σ-algebra for which all the values `W a (Re k z)`, `W a (Im k z)`
(`z ∈ U`) are measurable. Then the white-noise integrals `cW W a (k z)` have a version that is
jointly measurable in `(x, z)` for `m` and the Borel σ-algebra, and almost surely holomorphic on
`U`. (The sub-σ-algebra is needed in stage 4, where the constraints of the elimination must be
measurable, not only almost everywhere measurable, for a filtration generated by the noise. Taking `m` to be the ambient
σ-algebra gives the unrestricted statement.) -/
def AnalyticVersion : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ K W →
  ∀ (a : Fin K) (U : Set ℂ), IsOpen U → ∀ k : ℂ → ℝ → ℂ,
    (∀ z ∈ U, Measurable (k z)) →
    (∀ u : ℝ, 0 < u → DifferentiableOn ℂ (fun z : ℂ => k z u) U) →
    (∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      ∀ w ∈ Metric.ball z r, ∀ u : ℝ, 0 < u → ‖k w u‖ ≤ g u) →
    ∀ m : MeasurableSpace Ω, m ≤ mΩ →
    (∀ z ∈ U, Measurable[m] (W a (fun u : ℝ => (k z u).re)) ∧
      Measurable[m] (W a (fun u : ℝ => (k z u).im))) →
    ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod m (borel ℂ)] (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) U) ∧
      ∀ z ∈ U, G z =ᵐ[μ] cW W a (k z)

/-! ## Auxiliary weights as probability measures -/

/-- The auxiliary weights on `auxRange X` as a probability measure on `ℤ` (the Dirac measure at
`0` when they are not a probability weight; under `IsAuxMeasure` they are). -/
def auxProb (w : ℤ → ℝ) (X : ℝ) : Measure ℤ :=
  if (∀ D : ℤ, 0 ≤ w D) ∧ (∑ D ∈ auxRange X, w D) = 1 then
    ∑ D ∈ auxRange X, ENNReal.ofReal (w D) • Measure.dirac D
  else Measure.dirac 0

instance (w : ℤ → ℝ) (X : ℝ) : IsProbabilityMeasure (auxProb w X) := by
  unfold auxProb
  split_ifs with h
  · constructor
    simp
    rw [← ENNReal.ofReal_sum_of_nonneg (fun D _ => h.1 D), h.2, ENNReal.ofReal_one]
  · infer_instance

/-! ## Central limit theorem for character sums at primes -/

/-- **Round 3a, `CharSumCLT.lean`.** Under weights satisfying (4.1) for large `X`, let `v X`
be supported on the primes `p ≤ Y X`, with `Y^r ≤ X^{1/2}` eventually for every `r`,
`max_p |v X p| → 0` and `∑_p (v X p)² → σ²`. Then `∑_p v X p · χ_D(p)` converges in distribution
to the centered Gaussian of variance `σ²`. -/
def CharSumCLT : Prop :=
  ∀ (C₀ σ2 : ℝ) (w : ℝ → ℤ → ℝ) (Y : ℝ → ℕ) (v : ℝ → ℕ → ℝ),
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) →
    (∀ (X : ℝ) (p : ℕ), (¬ p.Prime ∨ Y X < p) → v X p = 0) →
    (∀ r : ℕ, ∀ᶠ X in atTop, (Y X : ℝ) ^ r ≤ X ^ (1 / 2 : ℝ)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p : ℕ, |v X p| ≤ ε) →
    Tendsto (fun X : ℝ => ∑ p ∈ Finset.range (Y X + 1), v X p ^ (2 : ℕ)) atTop (𝓝 σ2) →
    TendstoInDistribution
      (fun (X : ℝ) (D : ℤ) => ∑ p ∈ Finset.range (Y X + 1), v X p * (kronecker D p : ℝ))
      atTop (fun x : ℝ => x) (fun X : ℝ => auxProb (w X) X) (gaussianReal 0 σ2.toNNReal)

/-! ## Covariances -/

/-- `log(z+1) + log(1+w) - log(z+w) - log 2`: the covariance `∫ k_z k_w` (and, with `w̄` in
place of `w`, the covariance `∫ k_z conj k_w` of (5.5)). -/
def logCov (z w : ℂ) : ℂ :=
  Complex.log (z + 1) + Complex.log (1 + w) - Complex.log (z + w) - Complex.log 2

/-- **Round 3a, `NoiseCov.lean`.** For `Re z, Re w > 0`:
`∫_0^∞ k_z conj k_w = logCov z w̄` and `∫_0^∞ k_z k_w = logCov z w`. -/
def NoiseCovFormula : Prop :=
  ∀ z w : ℂ, 0 < z.re → 0 < w.re →
    (∫ u in Ioi (0 : ℝ), noiseKernel z u * (starRingEnd ℂ) (noiseKernel w u)) =
      logCov z ((starRingEnd ℂ) w) ∧
    (∫ u in Ioi (0 : ℝ), noiseKernel z u * noiseKernel w u) = logCov z w

/-- **Round 3a, `NoiseCov.lean`.** `k_z ∈ L²(0,∞)` for `Re z > 0`, and on `Re z ≥ η > 0`,
`‖k_z‖² ≤ C_η (1 + log(2 + |z|))`. -/
def NoiseKernelBound : Prop :=
  (∀ z : ℂ, 0 < z.re → MemLp (noiseKernel z) 2 (volume.restrict (Ioi (0 : ℝ)))) ∧
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ z : ℂ, η ≤ z.re →
    (∫ u in Ioi (0 : ℝ), ‖noiseKernel z u‖ ^ (2 : ℕ)) ≤ C * (1 + Real.log (2 + ‖z‖))

/-- `h_p(z) = p^{-1/2} (p^{-az} - p^{-a})` (§5.1, "Primes"). -/
def hcoef (a : ℝ) (p : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt p)⁻¹ : ℂ) * ((p : ℂ) ^ (-((a : ℂ) * z)) - (p : ℂ) ^ (-(a : ℂ)))

/-- `∂_t h_p(1+it) = p^{-1/2} (-i a log p) p^{-a(1+it)}`. -/
def hcoefDeriv (a : ℝ) (p : ℕ) (t : ℝ) : ℂ :=
  ((Real.sqrt p)⁻¹ : ℂ) * (-(I * (a : ℂ) * (Real.log p : ℂ))) *
    (p : ℂ) ^ (-((a : ℂ) * (1 + (t : ℂ) * I)))

/-- **Round 3a, `NoiseCov.lean`.** The covariances (5.5): as `a ↓ 0` with
`Y ≥ 1` eventually and `Y^{-2a}/a → 0`, uniformly for `t, s ∈ [-R, R]`, with `z = 1+it`, `w = 1+is`,
`∑_{p ≤ Y} b_i(p) conj b_j(p) h_p(z) conj h_p(w) → δ_{ij} logCov z w̄` and
`∑_{p ≤ Y} b_i(p) b_j(p) h_p(z) h_p(w) → δ_{ij} 1_{j real} logCov z w`.

An earlier formulation lacked `Y ≥ 1`: since `(0 : ℝ) ^ x = 0` for `x ≠ 0` in
Lean, `Y ≡ 0` satisfied `Y^{-2a}/a → 0` while the sums are empty, so that version was false. -/
def ArithCovariance : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (i j : Fin m) (R : ℝ) (a : ℝ → ℝ) (Y : ℝ → ℕ),
    Tendsto a atTop (𝓝[>] (0 : ℝ)) → (∀ᶠ X in atTop, 1 ≤ Y X) →
    Tendsto (fun X : ℝ => (Y X : ℝ) ^ (-(2 * a X)) / a X) atTop (𝓝 0) →
    TendstoUniformlyOn
      (fun (X : ℝ) (ts : ℝ × ℝ) => ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
        A.b i p 1 * (starRingEnd ℂ) (A.b j p 1) * hcoef (a X) p (1 + (ts.1 : ℂ) * I) *
          (starRingEnd ℂ) (hcoef (a X) p (1 + (ts.2 : ℂ) * I)))
      (fun ts : ℝ × ℝ => if i = j then
        logCov (1 + (ts.1 : ℂ) * I) ((starRingEnd ℂ) (1 + (ts.2 : ℂ) * I)) else 0)
      atTop (Icc (-R) R ×ˢ Icc (-R) R) ∧
    TendstoUniformlyOn
      (fun (X : ℝ) (ts : ℝ × ℝ) => ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
        A.b i p 1 * A.b j p 1 * hcoef (a X) p (1 + (ts.1 : ℂ) * I) *
          hcoef (a X) p (1 + (ts.2 : ℂ) * I))
      (fun ts : ℝ × ℝ => if i = j ∧ A.isReal j then
        logCov (1 + (ts.1 : ℂ) * I) (1 + (ts.2 : ℂ) * I) else 0)
      atTop (Icc (-R) R ×ˢ Icc (-R) R)

/-- **Round 3a, `NoiseCov.lean`.** `hcoefDeriv` is the `t`-derivative of `h_p(1+it)`, and the
second moment of `∂_t G_{j,X}(1+it) = ∑_{p ≤ Y} b_j(p) ∂_t h_p(1+it) χ_D(p)` under weights
satisfying (4.1) is bounded, uniformly for `|t| ≤ R` and large `X`, when `a ↓ 0` and
`Y⁴ ≤ X^{1/2}` eventually (the tightness step of Proposition 5.1). -/
def DerivSecondMoment : Prop :=
  (∀ (a : ℝ) (p : ℕ) (t : ℝ), 0 < p →
    HasDerivAt (fun s : ℝ => hcoef a p (1 + (s : ℂ) * I)) (hcoefDeriv a p t) t) ∧
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (j : Fin m) (C₀ R : ℝ) (a : ℝ → ℝ) (Y : ℝ → ℕ)
    (w : ℝ → ℤ → ℝ),
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) → Tendsto a atTop (𝓝[>] (0 : ℝ)) →
    (∀ᶠ X in atTop, (Y X : ℝ) ^ (4 : ℕ) ≤ X ^ (1 / 2 : ℝ)) →
    ∃ C : ℝ, ∀ᶠ X in atTop, ∀ t ∈ Icc (-R) R,
      (∑ D ∈ auxRange X, w X D *
        ‖∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
          A.b j p 1 * hcoefDeriv (a X) p t * (kronecker D p : ℂ)‖ ^ (2 : ℕ)) ≤ C

end

end LocalSigns
