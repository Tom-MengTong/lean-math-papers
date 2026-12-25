import LocalSigns.Stage3b

/-!
# Convergence of weighted integrals and local tests

`NodeCLT` and `LimitObjectExists` supply the finite-dimensional limits and analytic
versions. `Proposition_5_1` states the integral consequence of convergence on a segment
used by `Proposition_5_3`. The proof does not require a path-space limit.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## Block P1, `NodeCLT.lean` -/

/-- **Round 3c, `NodeCLT.lean`.** Joint convergence at finitely many points (the "nodes" in the
proof of Proposition 5.1): for points `1 + i t_k` and indices `j_k`, the vector
`(G_{j_k,X}(1 + i t_k))_k` of `primeSumG` values, with `a = 1/T`, `Y = cutoffY X`, converges in
distribution under weights satisfying (4.1) to `(𝒢_{j_k}(1 + i t_k))_k` on any probability space
carrying `2m` independent white noises.

Route: a real-linear functional `∑_k Re(γ_k ·)` of the vector is `∑_{p ≤ Y} v_p χ_D(p)` with
`v_p = ∑_k Re(γ_k b_{j_k}(p) h_p(1 + i t_k))`. `CharSumCLT` applies, with
`max_p |v_p| ≪ a → 0` and `∑ v_p² → σ²` by `ArithCovariance`. The same functional of the limit
has law `N(0, σ²)` by `NoiseGLaw` (with `NoiseKernelBound`) and `NoiseCovFormula`. Then
`TendstoInDistLawCongr` moves the limit to the white-noise space, and the complex part of
`CramerWoldVarying` gives the vector. -/
def NodeCLT : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (C₀ : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ), Admissible T →
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) Wn →
  ∀ (n : ℕ) (js : Fin n → Fin m) (ts : Fin n → ℝ),
    TendstoInDistribution
      (fun (X : ℝ) (D : ℤ) (k : Fin n) =>
        primeSumG A (js k) (cutoffY X) (1 / T X) D (1 + (ts k : ℂ) * I))
      atTop
      (fun (x : Ω) (k : Fin n) => noiseG A.isReal Wn (js k) (1 + (ts k : ℂ) * I) x)
      (fun X : ℝ => auxProb (w X) X) μ

/-- **Round 3c, `NodeCLT.lean`.** The limit objects exist: for every `m` and designation of real
indices there are a probability space, `2m` independent white noises on it, and analytic versions
`G_j` of `𝒢_j` on `Re z > 0` (jointly measurable, almost surely holomorphic, and almost surely
equal to `noiseG` at each point). From `WhiteNoiseExists`, `NoiseGVersion` (with the ambient
σ-algebra) and `NoiseKernelDominated`. -/
def LimitObjectExists : Prop :=
  ∀ (m : ℕ) (isReal : Fin m → Prop), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (G : Fin m → ℂ → Ω → ℂ),
      IsWhiteNoise μ (2 * m) Wn ∧
      (∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1)) ∧
      (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re}) ∧
      ∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG isReal Wn j z

/-! ## Block P2, `Prop51.lean` -/

/-- **Round 3c, `Prop51.lean`** (proved using `NodeCLT`). **Proposition 5.1**, in the
weighted integral formulation, with
`a = 1/T`, `Y = cutoffY X` and `R_j(z) = D_{λ_j}(az) B_{λ_j}(a)`:

* with probability tending to one, every `B_{λ_j}(a)` is nonzero;
* for `R > 0`, finitely many indices `j_k` (repetitions allowed) and deterministic complex
  weights `g_{X,k} → g_k` uniformly on `[-R, R]`, continuous there (`g_{X,k}` for large `X`),
  the vector `(∫_{-R}^{R} g_{X,k}(t) R_{j_k}(1+it) dt)_k` converges in distribution to
  `(∫_{-R}^{R} g_k(t) (1+it)^{-κ_{j_k}/2} e^{G_{j_k}(1+it)} dt)_k`, for every probability space
  with white noises `Wn` and analytic versions `G` of `𝒢_j`.

This replaces convergence in law in the uniform topology on the segment, which is only used
through such integrals in Proposition 5.3.

Route:
- Use `LogRatio` (for each `j`), and `RiemannSumConv` with `DerivSecondMoment`, to replace
  `R_j` by `(1+it)^{-κ_j/2} e^{G_{j,X}}` and `g_{X,k}` by `g_k`. First remove the factor
  `e^{e(t)}`, which is only bounded, using `sup |e^{G_{j,X}}| ≤ e^{√(2RM)}`.
- Discretize by Riemann sums and apply `NodeCLT` with continuous mapping.
- `ApproxDist` and `SlutskyVarying` conclude; `AuxProbBridge` converts sums of weights.

The weights `g₀ k` (and `g X k`) are only continuous on `Icc (-R) R`
and arbitrary elsewhere, so `Measurable (g₀ k)` is false in general. Measurability of the limit
vector goes through the measure restricted to the interval (`ContinuousOn.aestronglyMeasurable`,
`AEStronglyMeasurable.integral_prod_right'`). The two asymptotics of
`cutoffY` needed by `CharSumCLT`, `ArithCovariance` and `DerivSecondMoment`, namely `Y^r ≤ X^{1/2}`
eventually for each `r` and `Y^{-2a}/a → 0`, are proved in `NodeCLT.lean`. -/
def Proposition_5_1 : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (ρ : Fin m → ℕ → ℂ),
    (∀ j : Fin m, IsDirichletInverse (A.lam j) (ρ j)) →
  ∀ (C₀ : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ), Admissible T →
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) →
  Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ =>
      ∃ j : Fin m, dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) = 0), w X D) atTop (𝓝 0) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) Wn →
  ∀ G : Fin m → ℂ → Ω → ℂ, (∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1)) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re}) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG A.isReal Wn j z) →
  ∀ R : ℝ, 0 < R →
  ∀ (n : ℕ) (js : Fin n → Fin m) (g : ℝ → Fin n → ℝ → ℂ) (g₀ : Fin n → ℝ → ℂ),
    (∀ k : Fin n, ContinuousOn (g₀ k) (Icc (-R) R)) →
    (∀ᶠ X in atTop, ∀ k : Fin n, ContinuousOn (g X k) (Icc (-R) R)) →
    (∀ k : Fin n, TendstoUniformlyOn (fun X : ℝ => g X k) (g₀ k) atTop (Icc (-R) R)) →
    TendstoInDistribution
      (fun (X : ℝ) (D : ℤ) (k : Fin n) => ∫ t in (-R)..R, g X k t *
        (dirPoly (cutoffY X) (A.lam (js k)) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
          dirPoly (cutoffY X) (ρ (js k)) D ((1 / T X : ℝ) : ℂ)))
      atTop
      (fun (x : Ω) (k : Fin n) => ∫ t in (-R)..R, g₀ k t *
        ((1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ) *
          Complex.exp (G (js k) (1 + (t : ℂ) * I) x)))
      (fun X : ℝ => auxProb (w X) X) μ

/-! ## Block Q, `Prop53.lean` -/

/-- **Round 3c, `Prop53.lean`** (proved using `Proposition_5_1`). **Proposition 5.3.**
Take finitely many coordinates `k`, each given by:
- an index `j_k`;
- a kernel combination `c_k` whose continued Mellin transform is `s^{q_k}(1 + O(s))` at `0`
  (as for the adapted basis (2.9); the hypothesis of `MellinFactor`);
- a test function `φ_k`.

Let `Z_k = Z_{j_k,c_k,D}` be the coordinate `localZ` of §5.3, with `a = 1/T`,
`Y = cutoffY X` and `B_{λ_j}(a)`. Then the vector of pairings `(∫ Z_k φ_k)_k` converges in
distribution, under weights satisfying (4.1), to `(⟨V_k, φ_k⟩)_k`. Here `V_k` is the inverse
Laplace transform of `z^{q_k - κ_{j_k}/2} e^{G_{j_k}(z)} = z^{q_k - q_j} 𝓡_j(z)` (that is,
`∂_v^{q_k - q_j} V_j`), paired by `lapPair` on the line `Re z = 1`. The statement holds for every
probability space with white noises `Wn` and analytic versions `G` of `𝒢_j`. The tests need not
be supported in `(c, d)`; complex coordinates are kept complex (splitting them into real
coordinates is a continuous map).

Route:
- `TruncationError`;
- `LapPairFunctionC` and `BilateralTransform` (the pairing on `Re z = 1` of
  `a^{-q} 𝓜K(az) R_j(z)`);
- split the line at `|t| = N`: the tails are uniformly small by `TailBound`, with
  `Proposition_4_3` and `MellinFactor` on the arithmetic side and `Lemma52` on the limit side;
- `|t| ≤ N`: `Proposition_5_1` with weights `a^{-q} 𝓜K(a(1+it)) Λ_φ(1+it) / 2π`, which tend to
  `(1+it)^q Λ_φ(1+it) / 2π` (`MellinFactor`);
- `ApproxDist`.

Hints (reviews S2, M1, M2):
- `MellinFactor` gives neither the continuity of the weights on `[-N, N]` that
  `Proposition_5_1` asks for, nor the measurability of `t ↦ a^{-q} 𝓜K(a(1+it))` that
  `TailBound` asks for. Both follow, for `0 < a < 1`, from the analyticity of the continued
  transform on a strip containing the line `a(1+it)` (`MellinOrder.lean`), and from
  `testLaplaceEntire` for `Λ_φ`.
- `Proposition_5_1` needs `R > 0`, so for the `N`-th approximation of `ApproxDist` (with `N`
  starting at `0`) take `R = N + 1`.
- The line of `lapPair` is written `((1 : ℝ) : ℂ) + (t : ℂ) * I`; for the splice of the
  powers see `Prop53.splice`. -/
def Proposition_5_3 : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.AnalyticHyp →
  ∀ (ρ : Fin m → ℕ → ℂ), (∀ j : Fin m, IsDirichletInverse (A.lam j) (ρ j)) →
  ∀ (C₀ : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ), Admissible T →
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) Wn →
  ∀ G : Fin m → ℂ → Ω → ℂ, (∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1)) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re}) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG A.isReal Wn j z) →
  ∀ (n : ℕ) (js : Fin n → Fin m) (cs : (k : Fin n) → Fin (W.r (js k)) → ℝ) (qs : Fin n → ℤ)
    (gs : Fin n → ℂ → ℂ) (φs : Fin n → ℝ → ℝ),
    (∀ k : Fin n, AnalyticAt ℂ (gs k) 0 ∧ gs k 0 = 1 ∧
      W.mellinCont (js k) (cs k) =ᶠ[𝓝[≠] 0] (fun s : ℂ => s ^ (qs k) * gs k s)) →
    (∀ k : Fin n, IsTest (φs k)) →
    TendstoInDistribution
      (fun (X : ℝ) (D : ℤ) (k : Fin n) => ∫ v : ℝ,
        localZ A W (js k) (cs k) (qs k) (ρ (js k)) (cutoffY X) (T X) D v * (φs k v : ℂ))
      atTop
      (fun (x : Ω) (k : Fin n) =>
        lapPair (fun z : ℂ => z ^ ((((qs k : ℝ) - A.κ (js k) / 2) : ℝ) : ℂ) *
          Complex.exp (G (js k) z x)) 1 (φs k))
      (fun X : ℝ => auxProb (w X) X) μ

end

end LocalSigns
