import LocalSigns.Interfaces

/-!
# Interfaces for stage 2: pairings defined by vertical-line integrals

Stage 2 of the formalization of the paper. The distributions of
§5–§6 are never constructed. For `F` holomorphic on `Re z > 0` with polynomial growth on every
half-plane `Re z ≥ η > 0`, the pairing of its inverse Laplace transform with a test function is
*defined* by an integral along a vertical line:

  `⟨𝓛⁻¹F, φ⟩ = (1/2π) ∫ F(η+it) Λ_φ(η+it) dt`,  `Λ_φ(z) = ∫ e^{zv} φ(v) dv`.

This is the formula obtained after (5.9) in the manuscript by integrating in `t`. The targets
below are proved in separate files:

* `LaplacePair.lean`: `TestLaplaceDecay`, `TestLaplaceEntire`, `LapPairIntegrable`,
  `LapPairContourIndep`;
* `LaplaceSupport.lean`: `LapPairSupport`, `LapPairCausal` (assuming `TestLaplaceDecay` and
  `LapPairContourIndep`), `PolyGrowthOfL2`;
* `LaplaceFunction.lean`: `LapPairFunction` (assuming `TestLaplaceDecay`), `TestClosure`,
  `LapPairAlgebra`, `LapPairReal`, `LapPairLinear` (assuming `LapPairIntegrable`);
* `MellinFactor.lean`: `MellinFactor`, `TailBound`.

Every bound variable has an explicit type. Smoothness is `ContDiff ℝ ∞` (in mathlib `⊤` would
mean analytic).
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

/-! ## Definitions -/

/-- Test functions: smooth real functions with compact support. -/
def IsTest (φ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `Λ_φ(z) = ∫ e^{zv} φ(v) dv`, the two-sided Laplace transform of a test function at `-z`. -/
def testLaplace (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ v : ℝ, Complex.exp (z * (v : ℂ)) * (φ v : ℂ)

/-- The pairing of the inverse Laplace transform of `F` with `φ`, computed on the line
`Re z = η`: `(1/2π) ∫ F(η+it) Λ_φ(η+it) dt`. -/
def lapPair (F : ℂ → ℂ) (η : ℝ) (φ : ℝ → ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) *
    ∫ t : ℝ, F ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I)

/-- Polynomial growth on the closed half-plane `Re z ≥ η`. -/
def HasPolyGrowthOn (F : ℂ → ℂ) (η : ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, η ≤ z.re → ‖F z‖ ≤ C * (1 + ‖z‖) ^ N

/-- Holomorphic on `Re z > 0`, with polynomial growth on every half-plane `Re z ≥ η > 0`
(the growth condition of Lemma 5.2). -/
def LaplaceAdmissible (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z : ℂ | 0 < z.re} ∧ ∀ η : ℝ, 0 < η → HasPolyGrowthOn F η

/-! ## `LaplacePair.lean` -/

/-- For a test function supported in `(-∞, B]` and every `k`, on `Re z ≥ 0`:
`|Λ_φ(z)| ≤ C_k e^{B Re z} (1 + |z|)^{-k}`. -/
def TestLaplaceDecay : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ → ∀ B : ℝ, tsupport φ ⊆ Iic B → ∀ k : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re →
    ‖testLaplace φ z‖ ≤ C * Real.exp (z.re * B) / (1 + ‖z‖) ^ k

/-- `Λ_φ` is entire. -/
def TestLaplaceEntire : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ → Differentiable ℂ (testLaplace φ)

/-- The integrand of the pairing is integrable on every line `Re z = η > 0`. -/
def LapPairIntegrable : Prop :=
  ∀ F : ℂ → ℂ, LaplaceAdmissible F → ∀ φ : ℝ → ℝ, IsTest φ → ∀ η : ℝ, 0 < η →
    Integrable (fun t : ℝ => F ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I))
      volume

/-- The pairing does not depend on the line `Re z = η > 0`. -/
def LapPairContourIndep : Prop :=
  ∀ F : ℂ → ℂ, LaplaceAdmissible F → ∀ φ : ℝ → ℝ, IsTest φ → ∀ η η' : ℝ, 0 < η → 0 < η' →
    lapPair F η φ = lapPair F η' φ

/-! ## `LaplaceSupport.lean` -/

/-- Support (Lemma 5.2, last part): if `e^{bz} F(z)` also has polynomial growth on every
`Re z ≥ η > 0`, the pairing vanishes on test functions supported in `(-∞, b)`. -/
def LapPairSupport : Prop :=
  ∀ F : ℂ → ℂ, LaplaceAdmissible F → ∀ b : ℝ,
    (∀ η : ℝ, 0 < η → HasPolyGrowthOn (fun z : ℂ => Complex.exp ((b : ℂ) * z) * F z) η) →
    ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Iio b → ∀ η : ℝ, 0 < η → lapPair F η φ = 0

/-- Causality: the pairing vanishes on test functions supported in `(-∞, 0)`. -/
def LapPairCausal : Prop :=
  ∀ F : ℂ → ℂ, LaplaceAdmissible F → ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Iio 0 →
    ∀ η : ℝ, 0 < η → lapPair F η φ = 0

/-- Polynomial growth from weighted square integrability (the deterministic step of Lemma 5.2:
integrate the second moment against a negative power of `1 + |z|`, then use the disc mean value
inequality). -/
def PolyGrowthOfL2 : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.re} →
    (∀ η : ℝ, 0 < η → ∃ M : ℕ,
      IntegrableOn (fun z : ℂ => ‖F z‖ ^ (2 : ℕ) / (1 + ‖z‖) ^ M) {z : ℂ | η ≤ z.re} volume) →
    LaplaceAdmissible F

/-! ## `LaplaceFunction.lean` -/

/-- Functions (Proposition 5.3: integrating (5.9) in `t` recovers the integral against `φ`,
also for a discontinuous kernel): if `e^{-v} Z(v)` is integrable, then `∫ Z φ` equals the
pairing on the line `Re z = 1` of the bilateral transform `G(z) = ∫ e^{-zv} Z(v) dv`. -/
def LapPairFunction : Prop :=
  ∀ Z : ℝ → ℝ, AEStronglyMeasurable Z volume →
    Integrable (fun v : ℝ => Real.exp (-v) * Z v) volume → ∀ φ : ℝ → ℝ, IsTest φ →
      ((∫ v : ℝ, Z v * φ v : ℝ) : ℂ) =
        lapPair (fun z : ℂ => ∫ v : ℝ, Complex.exp (-(z * (v : ℂ))) * (Z v : ℂ)) 1 φ

/-- Test functions are closed under derivatives, translations, reflections, scalar multiples
and sums. -/
def TestClosure : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ → IsTest (deriv φ) ∧ (∀ b : ℝ, IsTest (fun v : ℝ => φ (v + b))) ∧
    (∀ t : ℝ, IsTest (fun v : ℝ => φ (t - v))) ∧ (∀ c : ℝ, IsTest (fun v : ℝ => c * φ v)) ∧
    ∀ ψ : ℝ → ℝ, IsTest ψ → IsTest (fun v : ℝ => φ v + ψ v)

/-- Derivatives correspond to multiplication by `z`, translations to multiplication by
`e^{-bz}`. -/
def LapPairAlgebra : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ →
    (∀ z : ℂ, testLaplace (deriv φ) z = -(z * testLaplace φ z)) ∧
    (∀ (b : ℝ) (z : ℂ), testLaplace (fun v : ℝ => φ (v + b)) z =
      Complex.exp (-((b : ℂ) * z)) * testLaplace φ z) ∧
    (∀ (F : ℂ → ℂ) (η : ℝ), lapPair (fun z : ℂ => z * F z) η φ = -lapPair F η (deriv φ)) ∧
    (∀ (F : ℂ → ℂ) (η b : ℝ),
      lapPair (fun z : ℂ => Complex.exp (-((b : ℂ) * z)) * F z) η φ =
        lapPair F η (fun v : ℝ => φ (v + b)))

/-- The pairing on a line `Re z = η > 0` is real when `F(z̄) = conj F(z)` on `Re z > 0`.

In the unrestricted version the conclusion was stated for every real `η`. That version
is false: on a line `Re z = η ≤ 0` the hypothesis says nothing about `F`. A Lean proof of its
negation is `LaplaceFunction.not_lapPairRealAllLines` in `LaplaceFunction.lean`. -/
def LapPairReal : Prop :=
  ∀ F : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)) →
    ∀ φ : ℝ → ℝ, IsTest φ → ∀ η : ℝ, 0 < η → (lapPair F η φ).im = 0

/-- Linearity of the pairing in `F` and in `φ`. -/
def LapPairLinear : Prop :=
  ∀ (F G : ℂ → ℂ), LaplaceAdmissible F → LaplaceAdmissible G → ∀ φ ψ : ℝ → ℝ, IsTest φ → IsTest ψ →
    ∀ (η : ℝ), 0 < η → ∀ (c : ℂ) (r : ℝ),
      lapPair (fun z : ℂ => F z + c * G z) η φ = lapPair F η φ + c * lapPair G η φ ∧
      lapPair F η (fun v : ℝ => φ v + r * ψ v) = lapPair F η φ + (r : ℂ) * lapPair F η ψ

/-! ## `MellinFactor.lean` -/

/-- The deterministic factor of Proposition 5.3: if the continued Mellin transform of a
combination is `s^q g(s)` near `0` with `g` analytic, `g(0) = 1`, then
`a^{-q} 𝓜K(a(1+it))` tends to `(1+it)^q` uniformly on `|t| ≤ R` as `a ↓ 0`, and is at most
`C (2 + |t|)^N` for all `0 < a ≤ a₀` and all `t`. -/
def MellinFactor : Prop :=
  ∀ (m : ℕ) (W : KernelData m), W.AnalyticHyp → ∀ (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ)
    (g : ℂ → ℂ), AnalyticAt ℂ g 0 → g 0 = 1 →
    W.mellinCont j c =ᶠ[𝓝[≠] 0] (fun s : ℂ => s ^ q * g s) →
    (∀ R : ℝ, TendstoUniformlyOn
        (fun (a : ℝ) (t : ℝ) => (a : ℂ) ^ (-q) * W.mellinCont j c ((a : ℂ) * (1 + (t : ℂ) * I)))
        (fun t : ℝ => (1 + (t : ℂ) * I) ^ q) (𝓝[>] (0 : ℝ)) (Icc (-R) R)) ∧
    ∃ (C : ℝ) (N : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ t : ℝ,
      ‖(a : ℂ) ^ (-q) * W.mellinCont j c ((a : ℂ) * (1 + (t : ℂ) * I))‖ ≤ C * (2 + |t|) ^ N

/-- The tail of Proposition 5.3, under any probability measure: if
`E|R(t)|² ≤ K (2+|t|)^C`, the factor `M` grows at most polynomially and `ψ` decays faster than
any power, then `E ∫_{|t|>R} |R M ψ| dt ≤ ε` for `R ≥ R₀`, with `R₀` depending only on the
constants (so uniformly over the samples). -/
def TailBound : Prop :=
  ∀ (K C C' : ℝ) (N : ℕ) (ψ : ℝ → ℂ), Measurable ψ →
    (∀ k : ℕ, ∃ Ck : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ Ck / (1 + |t|) ^ k) →
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (Rf : Ω → ℝ → ℂ) (M : ℝ → ℂ), Measurable (Function.uncurry Rf) → Measurable M →
      (∀ t : ℝ, ∫⁻ (x : Ω), (‖Rf x t‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ ≤ ENNReal.ofReal (K * (2 + |t|) ^ C)) →
      (∀ t : ℝ, ‖M t‖ ≤ C' * (2 + |t|) ^ N) →
      ∫⁻ (x : Ω), ∫⁻ t in {t : ℝ | R < |t|}, (‖Rf x t * M t * ψ t‖₊ : ℝ≥0∞) ∂volume ∂μ ≤
        ENNReal.ofReal ε

end

end LocalSigns
