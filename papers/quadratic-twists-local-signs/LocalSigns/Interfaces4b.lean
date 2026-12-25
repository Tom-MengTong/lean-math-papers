import LocalSigns.Stage4a

/-!
# Lemmas 6.2 and 6.3 and Proposition 6.1

The conclusion of `Lemma_6_3` concerns the event that mollified norms stay bounded.
`Proposition_6_1` extracts tests of both signs for all nonzero directions at once.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## Definitions -/

/-- The real coefficient space of the directions: complex coefficients, real at a real index.
Its real dimension is `D_*`. -/
def coeffSpace {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ) :
    Submodule ℝ ((j : Fin m) → Fin (r j) → ℂ) where
  carrier := {c | ∀ j : Fin m, isReal j → ∀ l : Fin (r j), (c j l).im = 0}
  add_mem' := by
    intro a b ha hb j hj l
    simp [ha j hj l, hb j hj l]
  zero_mem' := by
    intro j _ l
    simp
  smul_mem' := by
    intro t a ha j hj l
    simp [ha j hj l]

/-- The exponents `θ_{jl} = q_{jl} - κ_j/2`. -/
def dirExp {m : ℕ} {r : Fin m → ℕ} (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    (j : Fin m) (l : Fin (r j)) : ℝ :=
  (qs j l : ℝ) - κ j / 2

/-- `⟨Y_c, φ⟩ = ∑_{j,l} Re(c_{jl} ⟨L⁻¹(z^{θ_{jl}} F_j), φ⟩)`. -/
def dirPair {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ) (F : Fin m → ℂ → ℂ)
    (c : (j : Fin m) → Fin (r j) → ℂ) (φ : ℝ → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ l : Fin (r j),
    (c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * F j z) 1 φ).re

/-! ## Block E, `Lemma62.lean` -/

/-- **Round 4b, `Lemma62.lean`.** **Lemma 6.2.** For `θ ≥ -1/2` and a version `A` of the noise
integral on `(0, b)`, almost surely, for every nonzero polynomial `P` and every `δ > 0`, the
inverse of `P(z) z^θ e^{A(z)}`, i.e. `P(∂) w_{j,b}`, has no `L²` representative on `(-δ, δ)`.

Route:
- `L2RepPoly` reduces to `P = 1`. `ValueFromL2Rep` then gives `√n 𝓡_{j,b}(n) → 0`, where
  `z^θ e^{A}` is admissible by `TruncatedAdmissible`.
- The event `T_b = {√n 𝓡_{j,b}(n) → 0}` agrees a.s. with `T_{b/2^k}`, by `VersionAdditive` and
  `QDecay`; hence `μ T_b ∈ {0, 1}` by `TailZeroOne`, with measurable versions from
  `NoiseGVersionOn` and `VersionUnique`.
- `log|√n 𝓡_{j,b}(n)| = (θ + 1/2) log n + Re A(n)`, and `Re A(n)` is a nondegenerate centered
  Gaussian by `NoiseGLaw`. So `P(|√n 𝓡_{j,b}(n)| ≥ 1) ≥ 1/2`, and `μ T_b ≤ 1/2`. -/
def Lemma_6_2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) W →
  ∀ (isReal : Fin m → Prop) (j : Fin m) (b θ : ℝ), 0 < b → -(1 / 2 : ℝ) ≤ θ →
  ∀ A : ℂ → Ω → ℂ, Measurable (fun p : Ω × ℂ => A p.2 p.1) →
    (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => A z x) {z : ℂ | 0 < z.re}) →
    (∀ z : ℂ, 0 < z.re → A z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z)) →
    ∀ᵐ x ∂μ, ∀ P : Polynomial ℂ, P ≠ 0 → ∀ δ : ℝ, 0 < δ →
      ¬ HasL2RepOn (fun z : ℂ => P.eval z * (z ^ (θ : ℂ) * Complex.exp (A z x))) (-δ) δ

/-- **Round 4b, `Lemma62.lean`.** The deterministic step of Lemma 6.3: if the mollified functions `v ↦ ⟨u, ψ_n(v - ·)⟩`
(`ψ_n(s) = 2^n ψ(2^n s)`) have `L²(-δ, δ)` norms bounded along a subsequence, then `u` has an `L²`
representative on `(-δ, δ)`. For `φ` supported there, `∫ (u * ψ_n) φ` equals the pairing of `u`
with `φ` mollified by the reflection of `ψ_n` (`PairingIntegralSwap`), which tends to `⟨u, φ⟩`
(`MollifierPairing`); Cauchy–Schwarz then gives the bound. -/
def MollifiedL2Rep : Prop :=
  ∀ F : ℂ → ℂ, LaplaceAdmissible F → ∀ ψ : ℝ → ℝ, IsTest ψ → (∀ v : ℝ, 0 ≤ ψ v) →
    (∫ v : ℝ, ψ v) = 1 → ∀ δ : ℝ, 0 < δ →
    (∃ K : ℝ, ∃ᶠ n : ℕ in atTop, (∫ v in (-δ)..δ,
      ‖lapPair F 1 (fun s : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (v - s)))‖ ^ (2 : ℕ)) ≤ K) →
    HasL2RepOn F (-δ) δ

/-! ## Block F, `Lemma63.lean` -/

/-- **Round 4b, `Lemma63.lean`** (proved using `Lemma_6_2` and `MollifiedL2Rep`). **Lemma 6.3**, in the form
needed by `ae_iInf_survive_eq_bot` (its `hkill`).

Setting:
- coordinates of (6.1): `F_j = e^{A_j}(1 + Q_j)`, with `A_j` the noise on `(0, b)` and `Q_j` the
  integral of `qKernel` on `(b, rr)`;
- `b ≤ l < s₀ < s₁ < rr`, and a direction `P` measurable for the noise up to `l`, never zero;
- a nonnegative mollifier `ψ` with `∫ ψ = 1`, and `ψ_n(s) = 2^n ψ(2^n s)`.

Conclusion: almost surely the integrals `∫_{s₀}^{s₁} |(Y_P * ψ_n)(t)| dt`, where
`(Y_P * ψ_n)(t) = ⟨Y_P, ψ_n(t - ·)⟩`, are not bounded by any fixed `M` for all `n`.

Route (manuscript proof of Lemma 6.3):
- Split `Q_j` at `l` (`VersionAdditive`).
- Freeze the past (`Freezing`, with identity maps and `noiseSigma W (Ioc 0 l)`, independent of the
  noise on `(l, rr)` by `NoiseSigmaIndep`).
- The new-noise part at each `t` is Gaussian by `StochFubiniDet`, with variance at least that of
  the first index `j` with `P_j ≠ 0`. Use `RealIndexConj` at a real index.
- Apply `GaussSmallBall`. The variance tends to infinity a.s. by `Lemma_6_2`, through
  `PairingIntegralSwap` and `MollifierPairing`.
- Conclude by dominated convergence. -/
def Lemma_6_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) W →
  ∀ (isReal : Fin m → Prop) (r : Fin m → ℕ) (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    (hr : ∀ j : Fin m, 0 < r j), (∀ j : Fin m, StrictMono (qs j)) →
    (∀ j : Fin m, -(1 / 2 : ℝ) ≤ (qs j ⟨0, hr j⟩ : ℝ) - κ j / 2) →
  ∀ (b l s₀ s₁ rr : ℝ), 0 < b → b ≤ l → l < s₀ → s₀ < s₁ → s₁ < rr →
  ∀ A Q : Fin m → ℂ → Ω → ℂ,
    (∀ j : Fin m, Measurable (fun p : Ω × ℂ => A j p.2 p.1)) →
    (∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1)) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => A j z x) {z : ℂ | 0 < z.re}) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Q j z x) {z : ℂ | 0 < z.re}) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re →
      A j z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z)) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re → Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioo b rr) z)) →
  ∀ ψ : ℝ → ℝ, IsTest ψ → (∀ v : ℝ, 0 ≤ ψ v) → (∫ v : ℝ, ψ v) = 1 →
  ∀ P : Ω → ((j : Fin m) → Fin (r j) → ℂ), Measurable[noiseSigma W (Ioc 0 l)] P →
    (∀ x : Ω, P x ∈ coeffSpace isReal r) → (∀ x : Ω, P x ≠ 0) → ∀ M : ℝ,
    μ {x : Ω | ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁,
      (‖dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (A j z x) * (1 + Q j z x))
        (P x) (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal M} = 0

/-! ## Block G1, `NewCoordOsc.lean` -/

/-- **Round 4b, `NewCoordOsc.lean`** (proved using `Lemma_6_3`). The elimination of the
proof of Proposition 6.1, in the coordinates of (6.1), for one `b > 0` and one interval
`[α, β] ⊂ (b, 2b)`. Here `F_j = e^{A_j}(1 + Q_j)` with `Q_j = Q_{j,b}`. Conclusion: almost surely
no nonzero direction `c` is bounded on `[α, β]`, i.e. satisfies `|⟨Y_c, φ⟩| ≤ M ‖φ‖_∞` for all tests
supported there.

Route:
- **Intervals.** Take infinitely many intervals `J_h ⊂ (l_h, r_h)` increasing in `[α, β]`, with
  the filtration `𝓕 h = noiseSigma W (Ioc 0 l_h)`.
- **Constraints.** Pair with the tests `∫ h_i(t) ψ_{2^{-n}}(t - ·) dt`, where the `h_i` are
  rational step functions with `|h_i| ≤ 1`, and take bounds `c = 1`.
- **Strict measurability.** Write the constraints with versions truncated at `r_h`, measurable
  for `noiseSigma` (`NoiseGVersionOn`). Connect them to `Q_j` by `TruncationNoContribution`, and
  to the given versions by `VersionUnique`.
- **Killing directions.** `hkill` comes from `Lemma_6_3`, through `PairingIntegralSwap` (the
  supremum over the step functions gives `∫ |Y * ψ_n|`).
- **Conclusion.** `ae_iInf_survive_eq_bot`. -/
def NewCoordOsc : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) W →
  ∀ (isReal : Fin m → Prop) (r : Fin m → ℕ) (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    (hr : ∀ j : Fin m, 0 < r j), (∀ j : Fin m, StrictMono (qs j)) →
    (∀ j : Fin m, -(1 / 2 : ℝ) ≤ (qs j ⟨0, hr j⟩ : ℝ) - κ j / 2) →
  ∀ (b α β : ℝ), 0 < b → b < α → α < β → β < 2 * b →
  ∀ A Q : Fin m → ℂ → Ω → ℂ,
    (∀ j : Fin m, Measurable (fun p : Ω × ℂ => A j p.2 p.1)) →
    (∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1)) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => A j z x) {z : ℂ | 0 < z.re}) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Q j z x) {z : ℂ | 0 < z.re}) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re →
      A j z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z)) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re → Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioi b) z)) →
  ∀ᵐ x ∂μ, ∀ c : (j : Fin m) → Fin (r j) → ℂ, c ∈ coeffSpace isReal r → c ≠ 0 →
    ¬ ∃ M : ℝ, ∀ φ : ℝ → ℝ, IsTest φ → tsupport φ ⊆ Icc α β → ∀ K : ℝ, (∀ v : ℝ, |φ v| ≤ K) →
      |dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (A j z x) * (1 + Q j z x))
        c φ| ≤ M * K

/-! ## Block G2, `Prop61.lean` -/

/-- **Round 4b, `Prop61.lean`** (proved using `NewCoordOsc`). **Proposition 6.1** (the
form used in §7): under the threshold (2.6), for any probability space with white noises `W` and
any analytic versions `G` of `𝒢_j`, almost surely, for every interval `(a, a') ⊂ (0, ∞)` and every
nonzero direction `c`, there are nonnegative tests `φ₊`, `φ₋` supported in `(a, a')` with
`⟨Y_c, φ₊⟩ > 0` and `⟨Y_c, φ₋⟩ < 0`, where `⟨Y_c, φ⟩ = ∑ Re(c_{jl} ⟨L⁻¹(z^{q_{jl}-κ_j/2} e^{G_j}), φ⟩)`.

Route:
- For rational `b` and `[α, β] ⊂ (a, a') ∩ (b, 2b)`, construct versions `A`, `Q`
  (`NoiseGVersionOn`, `QKernelDominated`).
- `SplitPairing` and the linearity of pairings (`TruncatedAdmissible`) give
  `⟨Y_c⟩ = ⟨Y^{new}_{c'}⟩` with `c'_{jl} = c_{jl} e^{-Q_j(1)}`. Here `c' ∈ coeffSpace`, since
  `Q_j(1)` is real at a real index by `RealIndexConj`.
- `NewCoordOsc` makes `Y_c` unbounded on `[α, β]`, and `PositiveBounded` (applied to `±c`) turns
  this into tests of both signs.
- Take the countable intersection over rational `b, α, β`. -/
def Proposition_6_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) W →
  ∀ (isReal : Fin m → Prop) (r : Fin m → ℕ) (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    (hr : ∀ j : Fin m, 0 < r j), (∀ j : Fin m, StrictMono (qs j)) →
    (∀ j : Fin m, -(1 / 2 : ℝ) ≤ (qs j ⟨0, hr j⟩ : ℝ) - κ j / 2) →
  ∀ G : Fin m → ℂ → Ω → ℂ, (∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1)) →
    (∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re}) →
    (∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG isReal W j z) →
  ∀ᵐ x ∂μ, ∀ a a' : ℝ, 0 < a → a < a' →
    ∀ c : (j : Fin m) → Fin (r j) → ℂ, c ∈ coeffSpace isReal r → c ≠ 0 →
    ∃ φp φm : ℝ → ℝ, IsTest φp ∧ IsTest φm ∧ (∀ v : ℝ, 0 ≤ φp v) ∧ (∀ v : ℝ, 0 ≤ φm v) ∧
      tsupport φp ⊆ Ioo a a' ∧ tsupport φm ⊆ Ioo a a' ∧
      0 < dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c φp ∧
      dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c φm < 0

end

end LocalSigns
