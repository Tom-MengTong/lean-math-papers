import LocalSigns.Stage3a

/-!
# Gaussian laws, local approximations and Mellin inversion

The declarations below specify the estimates used to pass from prime sums
to the weighted integrals of Section 5. See `Stage3b.lean` for the proofs.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## Definitions -/

/-- The white-noise integral of a complex kernel `κ` on the noises of index `j`, normalized as
in (5.1): `W_{2j}(κ)` at a real index, `(W_{2j}(κ) + i W_{2j+1}(κ)) / √2` at a complex index.
`noiseG` is the case `κ = noiseKernel z` (`noiseG_eq_noiseGval`); the truncated integrals of
Lemma 5.2 and §6 are other kernels. -/
def noiseGval {Ω : Type} {m : ℕ} (isReal : Fin m → Prop) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ)
    (j : Fin m) (κ : ℝ → ℂ) (x : Ω) : ℂ :=
  if isReal j then cW W ⟨2 * j, by omega⟩ κ x
  else (cW W ⟨2 * j, by omega⟩ κ x + I * cW W ⟨2 * j + 1, by omega⟩ κ x) / (Real.sqrt 2 : ℂ)

lemma noiseG_eq_noiseGval {Ω : Type} {m : ℕ} (isReal : Fin m → Prop)
    (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (j : Fin m) (z : ℂ) (x : Ω) :
    noiseG isReal W j z x = noiseGval isReal W j (noiseKernel z) x := rfl

/-- `G_{j,X}(z) = ∑_{p ≤ Y} b_j(p) h_p(z) χ_D(p)` (§5.1, "Primes"), with `h_p = hcoef a p`. -/
def primeSumG {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) (z : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, A.b j p 1 * hcoef a p z * (kronecker D p : ℂ)

/-- The prime-power terms of (5.4):
`∑_{p ≤ Y} ∑_{ℓ ≥ 2, p^ℓ ≤ Y} b_j(p,ℓ) χ_D(p)^ℓ (p^{-ℓaz} - p^{-ℓa}) / (ℓ p^{ℓ/2})`. -/
def primePowerSum {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) (z : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
    ∑ ℓ ∈ (Finset.Icc 2 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y),
      A.b j p ℓ * (kronecker D p : ℂ) ^ ℓ / ((ℓ : ℂ) * ((Real.sqrt p : ℝ) : ℂ) ^ ℓ) *
        ((p : ℂ) ^ (-((ℓ : ℂ) * (a : ℂ) * z)) - (p : ℂ) ^ (-((ℓ : ℂ) * (a : ℂ))))

/-- `U_{j,K,χ}(x)` of (2.5) for the combination `K = ∑_l c_l K_{j,l}` of the basis of `𝒦_j`. -/
def combSum {m : ℕ} (A : ArithData m) (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (χ : ℕ → ℤ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, A.lam j (n + 1) * (χ (n + 1) : ℂ) / (Real.sqrt (n + 1 : ℝ) : ℂ) *
    (W.comb j c ((n + 1 : ℝ) * x) : ℂ)

/-- The sum of `combSum` truncated at `n ≤ Y`. -/
def combSumTrunc {m : ℕ} (A : ArithData m) (W : KernelData m) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (χ : ℕ → ℤ) (Y : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 Y, A.lam j n * (χ n : ℂ) / (Real.sqrt (n : ℝ) : ℂ) *
    (W.comb j c ((n : ℝ) * x) : ℂ)

/-- `Z_{j,l,D}(v) = a^{-1-q} B_λ(a) U_{j,K,χ_D}(e^{-v/a})` of §5.3 with `a = 1/T`, for a
combination `c` (an element of the adapted basis) and an integer `q` (its order). -/
def localZ {m : ℕ} (A : ArithData m) (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ) (v : ℝ) : ℂ :=
  ((T ^ (1 + q) : ℝ) : ℂ) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ) *
    combSum A W j c (fun n : ℕ => kronecker D n) (Real.exp (-(v * T)))

/-- `Z^{≤Y}`: `localZ` with the sum truncated at `n ≤ Y` (proof of Proposition 5.3). -/
def localZTrunc {m : ℕ} (A : ArithData m) (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ) (v : ℝ) : ℂ :=
  ((T ^ (1 + q) : ℝ) : ℂ) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ) *
    combSumTrunc A W j c (fun n : ℕ => kronecker D n) Y (Real.exp (-(v * T)))

/-- Left Riemann sums on `[-R, R]` with `N` points: `(2R/N) ∑_{i<N} f(-R + 2Ri/N)`. -/
def riemannSum (R : ℝ) (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  ((2 * R / (N : ℝ) : ℝ) : ℂ) * ∑ i ∈ Finset.range N, f (-R + 2 * R * (i : ℝ) / (N : ℝ))

/-! ## Block E, `Lemma52.lean`: the limit process -/

/-- **Round 3b, `Lemma52.lean`.** A real linear combination `∑_i Re(γ_i 𝒢_i)` of values
`𝒢_i = noiseGval isReal W (js i) (κs i)` with square-integrable kernels is a centered Gaussian.
Its variance comes from `E[𝒢_i conj 𝒢_{i'}] = δ_{js i, js i'} ∫ κ_i conj κ_{i'}` and
`E[𝒢_i 𝒢_{i'}] = δ_{js i, js i'} 1_{js i real} ∫ κ_i κ_{i'}`, through
`Re a · Re b = (Re(a conj b) + Re(a b)) / 2`. -/
def NoiseGLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ),
    IsWhiteNoise μ (2 * m) W → ∀ (isReal : Fin m → Prop) (n : ℕ) (js : Fin n → Fin m)
    (κs : Fin n → ℝ → ℂ) (γ : Fin n → ℂ),
    (∀ i : Fin n, MemLp (κs i) 2 (volume.restrict (Ioi (0 : ℝ)))) →
    HasLaw (fun x : Ω => ∑ i : Fin n, (γ i * noiseGval isReal W (js i) (κs i) x).re)
      (gaussianReal 0 (Real.toNNReal (∑ i : Fin n, ∑ i' : Fin n, (1 / 2 : ℝ) *
        (γ i * (starRingEnd ℂ) (γ i') * (if js i = js i' then
            ∫ u in Ioi (0 : ℝ), κs i u * (starRingEnd ℂ) (κs i' u) else 0) +
          γ i * γ i' * (if js i = js i' ∧ isReal (js i) then
            ∫ u in Ioi (0 : ℝ), κs i u * κs i' u else 0)).re))) μ

/-- **Round 3b, `Lemma52.lean`.** The kernel of (5.1) satisfies the hypotheses of
`AnalyticVersion` on the half-plane `Re z > 0` (proof of Lemma 5.2: for `u ≤ 1` use
`|e^{-zu} - e^{-u}| ≤ min(2, |z - 1| u)`, for `u > 1` exponential decay). -/
def NoiseKernelDominated : Prop :=
  (∀ z : ℂ, Measurable (noiseKernel z)) ∧
  (∀ u : ℝ, Differentiable ℂ (fun z : ℂ => noiseKernel z u)) ∧
  ∀ z : ℂ, 0 < z.re → ∃ r : ℝ, 0 < r ∧ ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
    ∀ w ∈ Metric.ball z r, ∀ u : ℝ, 0 < u → ‖noiseKernel w u‖ ≤ g u

/-- **Round 3b, `Lemma52.lean`.** Analytic versions of `z ↦ noiseGval isReal W j (k z)` on
`Re z > 0` for a holomorphic, locally `L²`-dominated kernel family, measurable for any
sub-σ-algebra `mS` for which the white-noise values on the noises used are measurable
(`AnalyticVersion` applied to the noises `2j` and, at a complex index, `2j + 1`).

In a proof, once `mS` is introduced it is the most recent local instance, so an unannotated
`Measurable` about `Ω` or `Ω × ℂ` refers to `mS`; write `Measurable[mΩ]` (or use `@`) for the
ambient σ-algebra. -/
def NoiseGVersion : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) W →
  ∀ (isReal : Fin m → Prop) (j : Fin m) (k : ℂ → ℝ → ℂ),
    (∀ z : ℂ, 0 < z.re → Measurable (k z)) →
    (∀ u : ℝ, 0 < u → DifferentiableOn ℂ (fun z : ℂ => k z u) {z : ℂ | 0 < z.re}) →
    (∀ z : ℂ, 0 < z.re → ∃ r : ℝ, 0 < r ∧ ∃ g : ℝ → ℝ,
      MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      ∀ w ∈ Metric.ball z r, ∀ u : ℝ, 0 < u → ‖k w u‖ ≤ g u) →
    ∀ mS : MeasurableSpace Ω, mS ≤ mΩ →
    (∀ z : ℂ, 0 < z.re → ∀ a : Fin (2 * m),
      ((a : ℕ) = 2 * (j : ℕ) ∨ (¬ isReal j ∧ (a : ℕ) = 2 * (j : ℕ) + 1)) →
      Measurable[mS] (W a (fun u : ℝ => (k z u).re)) ∧
        Measurable[mS] (W a (fun u : ℝ => (k z u).im))) →
    ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod mS (borel ℂ)] (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j (k z)

/-- **Round 3b, `Lemma52.lean`.** The step of Lemma 5.2 from moments to growth, for any random
function: if `F` is jointly measurable, almost surely holomorphic on `Re z > 0`, and its second
moment grows at most polynomially on every half-plane `Re z ≥ η > 0`, then almost surely `F` is
`LaplaceAdmissible` (Tonelli against a negative power of `1 + |z|`, then `PolyGrowthOfL2`, for a
sequence `η ↓ 0`). §6.1 needs it also for `e^{bz} Q_{j,b}(z)`, which is not of the form
`z^θ e^{G}`. -/
def MomentToAdmissible : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ F : ℂ → Ω → ℂ, Measurable (fun p : Ω × ℂ => F p.2 p.1) →
    (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => F z x) {z : ℂ | 0 < z.re}) →
    (∀ η : ℝ, 0 < η → ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, η ≤ z.re →
      ∫⁻ (x : Ω), (‖F z x‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ ≤ ENNReal.ofReal (C * (2 + ‖z‖) ^ N)) →
    ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => F z x)

/-- **Round 3b, `Lemma52.lean`.** The core of Lemma 5.2: let `G` be jointly measurable and
almost surely holomorphic on `Re z > 0`, with `Re G(z)` centered Gaussian of variance
`v(z) ≤ C_η (1 + log(2 + |z|))` on `Re z ≥ η`. Then for every real `θ`,
`E|z^θ e^{G(z)}|² ≤ C (2 + |z|)^N` on `Re z ≥ η` (Gaussian exponential moments), and almost
surely `z^θ e^{G(z)}` is `LaplaceAdmissible` (`MomentToAdmissible`). -/
def Lemma52Core : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (G : ℂ → Ω → ℂ) (v : ℂ → ℝ≥0), Measurable (fun p : Ω × ℂ => G p.2 p.1) →
    (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) →
    (∀ z : ℂ, 0 < z.re → HasLaw (fun x : Ω => (G z x).re) (gaussianReal 0 (v z)) μ) →
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ z : ℂ, η ≤ z.re → (v z : ℝ) ≤ C * (1 + Real.log (2 + ‖z‖))) →
    ∀ θ : ℝ,
      (∀ η : ℝ, 0 < η → ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, η ≤ z.re →
        ∫⁻ (x : Ω), (‖z ^ (θ : ℂ) * Complex.exp (G z x)‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ ≤
          ENNReal.ofReal (C * (2 + ‖z‖) ^ N)) ∧
      ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (G z x))

/-- **Round 3b, `Lemma52.lean`.** **Lemma 5.2.** For a version `G` of
`z ↦ noiseGval isReal W j (k z)` (as given by `NoiseGVersion`), where `‖k_z‖² ≤ C_η (1 + log(2 + |z|))`
on `Re z ≥ η` (by `NoiseKernelBound` for `k = noiseKernel`; also for its truncations to
`0 < u < b`), and every real `θ`: the second-moment bound and almost sure
`LaplaceAdmissible` of `Lemma52Core` for `z^θ e^{G(z)}`. With `θ = θ_j` this is
`𝓡_j = z^{θ_j} e^{𝒢_j}`; with `θ = q_{j,l} - κ_j/2` the limiting transforms of
Proposition 5.3. -/
def Lemma52 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ), IsWhiteNoise μ (2 * m) W →
  ∀ (isReal : Fin m → Prop) (j : Fin m) (k : ℂ → ℝ → ℂ),
    (∀ z : ℂ, 0 < z.re → MemLp (k z) 2 (volume.restrict (Ioi (0 : ℝ)))) →
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ z : ℂ, η ≤ z.re →
      (∫ u in Ioi (0 : ℝ), ‖k z u‖ ^ (2 : ℕ)) ≤ C * (1 + Real.log (2 + ‖z‖))) →
    ∀ G : ℂ → Ω → ℂ, Measurable (fun p : Ω × ℂ => G p.2 p.1) →
    (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) →
    (∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j (k z)) →
    ∀ θ : ℝ,
      (∀ η : ℝ, 0 < η → ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, η ≤ z.re →
        ∫⁻ (x : Ω), (‖z ^ (θ : ℂ) * Complex.exp (G z x)‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ ≤
          ENNReal.ofReal (C * (2 + ‖z‖) ^ N)) ∧
      ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (G z x))

/-! ## Block F, `LogRatio.lean`: (5.3)–(5.4) and the prime powers -/

/-- **Round 3b, `LogRatio.lean`** (proved using `PrimePowerTerms`). (5.3) at `z = 1`,
(5.4) and the prime powers in the proof of Proposition 5.1 (manuscript numbering: (5.2) is the
convergence in law of Proposition 5.1 itself, `eq:limitR`): for fixed `R` and `ε > 0`, with probability tending
to one under weights satisfying (4.1), with `a = 1/T`, `Y = cutoffY X`, `R_j(z) = D_λ(az) B_λ(a)`:
`|D_λ(a) B_λ(a) - 1| ≤ ε`, and for every `|t| ≤ R`,
`R_j(1+it) = D_λ(a) B_λ(a) exp(G_{j,X}(1+it) - (κ_j/2) log(1+it) + e)` with `|e| ≤ ε`.
In particular `B_λ(a) ≠ 0` with probability tending to one (the second assertion of
Proposition 5.1). -/
def LogRatio : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (j : Fin m) (ρ : ℕ → ℂ), IsDirichletInverse (A.lam j) ρ →
  ∀ (C₀ R : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ), Admissible T →
    (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ (
        ‖dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
            dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) - 1‖ ≤ ε ∧
        ∀ t ∈ Icc (-R) R, ∃ e : ℂ, ‖e‖ ≤ ε ∧
          dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
              dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) =
            dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
              dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) *
              Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) -
                ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) + e))), w X D)
      atTop (𝓝 0)

/-! ## Block G, `DistTools.lean`: tools for convergence in distribution -/

/-- **Round 3b, `DistTools.lean`.** Slutsky's lemma for laws under measures that vary with `X`
(mathlib's `tendstoInDistribution_of_tendstoInMeasure_sub` has one fixed measure): if `U_X → Z`
in distribution and `‖V_X - U_X‖ → 0` in probability, then `V_X → Z` in distribution. -/
def SlutskyVarying : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Ω : ℝ → Type) [∀ X : ℝ, MeasurableSpace (Ω X)]
    (μ : (X : ℝ) → Measure (Ω X)) [∀ X : ℝ, IsProbabilityMeasure (μ X)]
    (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U V : (X : ℝ) → Ω X → E) (Z : Ω' → E),
    TendstoInDistribution U atTop Z μ μ' → (∀ X : ℝ, AEMeasurable (V X) (μ X)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun X : ℝ => μ X {x : Ω X | ε ≤ ‖V X x - U X x‖}) atTop (𝓝 0)) →
    TendstoInDistribution V atTop Z μ μ'

/-- **Round 3b, `DistTools.lean`.** The approximation theorem (Billingsley, *Convergence of
probability measures*, Theorem 3.2), for measures that vary with `X`: if `V_{N,X} → V_N` in
distribution as `X → ∞` for each `N`, `V_N → Z` in distribution as `N → ∞`, and
`lim_N limsup_X P(‖U_X - V_{N,X}‖ ≥ ε) = 0` for every `ε > 0`, then `U_X → Z` in
distribution. -/
def ApproxDist : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Ω : ℝ → Type) [∀ X : ℝ, MeasurableSpace (Ω X)]
    (μ : (X : ℝ) → Measure (Ω X)) [∀ X : ℝ, IsProbabilityMeasure (μ X)]
    (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : (X : ℝ) → Ω X → E) (V : ℕ → (X : ℝ) → Ω X → E) (VL : ℕ → Ω' → E) (Z : Ω' → E),
    (∀ X : ℝ, AEMeasurable (U X) (μ X)) →
    (∀ N : ℕ, TendstoInDistribution (V N) atTop (VL N) μ μ') →
    TendstoInDistribution VL atTop Z (fun _ : ℕ => μ') μ' →
    (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ᶠ X in atTop,
      μ X {x : Ω X | ε ≤ ‖U X x - V N X x‖} ≤ ENNReal.ofReal δ) →
    TendstoInDistribution U atTop Z μ μ'

/-- **Round 3b, `DistTools.lean`.** The Cramér–Wold criterion for measures that vary with `X`
and the index `X → ∞` in `ℝ` (mathlib's `tendstoInDistribution_iff_tendstoInDistribution_inner`
has one fixed measure and a sequence), for real vectors and, with the real-linear functionals
`z ↦ ∑ Re(γ_k z_k)`, for complex vectors. -/
def CramerWoldVarying : Prop :=
  ∀ (n : ℕ) (Ω : ℝ → Type) [∀ X : ℝ, MeasurableSpace (Ω X)] (μ : (X : ℝ) → Measure (Ω X))
    [∀ X : ℝ, IsProbabilityMeasure (μ X)]
    (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'],
    (∀ (V : (X : ℝ) → Ω X → (Fin n → ℝ)) (V' : Ω' → (Fin n → ℝ)),
      (∀ X : ℝ, AEMeasurable (V X) (μ X)) → AEMeasurable V' μ' →
      (∀ c : Fin n → ℝ, TendstoInDistribution (fun (X : ℝ) (x : Ω X) => ∑ k : Fin n, c k * V X x k)
        atTop (fun x : Ω' => ∑ k : Fin n, c k * V' x k) μ μ') →
      TendstoInDistribution V atTop V' μ μ') ∧
    (∀ (V : (X : ℝ) → Ω X → (Fin n → ℂ)) (V' : Ω' → (Fin n → ℂ)),
      (∀ X : ℝ, AEMeasurable (V X) (μ X)) → AEMeasurable V' μ' →
      (∀ γ : Fin n → ℂ, TendstoInDistribution
        (fun (X : ℝ) (x : Ω X) => ∑ k : Fin n, (γ k * V X x k).re)
        atTop (fun x : Ω' => ∑ k : Fin n, (γ k * V' x k).re) μ μ') →
      TendstoInDistribution V atTop V' μ μ')

/-- **Round 3b, `DistTools.lean`.** Convergence in distribution only sees the law of the limit,
so the limit can be replaced by a random variable with the same law on another probability space:
e.g. the identity on `(ℝ, N(0, σ²))` in `CharSumCLT` by a white-noise sum whose law `NoiseGLaw`
gives. -/
def TendstoInDistLawCongr : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (Ω : ℝ → Type) [∀ X : ℝ, MeasurableSpace (Ω X)] (μ : (X : ℝ) → Measure (Ω X))
    [∀ X : ℝ, IsProbabilityMeasure (μ X)]
    (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Ω'' : Type) [MeasurableSpace Ω''] (μ'' : Measure Ω'') [IsProbabilityMeasure μ'']
    (U : (X : ℝ) → Ω X → E) (Z : Ω' → E) (Z' : Ω'' → E),
    TendstoInDistribution U atTop Z μ μ' → AEMeasurable Z' μ'' → μ''.map Z' = μ'.map Z →
    TendstoInDistribution U atTop Z' μ μ''

/-- **Round 3b, `DistTools.lean`.** The bridge between finite sums of weights (as in
`Lemma_4_2`, `Proposition_4_3`, `LogRatio`) and the measure `auxProb`: for a probability weight
on `auxRange X`, measures of sets, lower integrals and Bochner integrals are the weighted
sums. -/
def AuxProbBridge : Prop :=
  ∀ (X : ℝ) (w : ℤ → ℝ), (∀ D : ℤ, 0 ≤ w D) → (∑ D ∈ auxRange X, w D) = 1 →
    (∀ S : Set ℤ, auxProb w X S =
      ENNReal.ofReal (∑ D ∈ (auxRange X).filter (fun D : ℤ => D ∈ S), w D)) ∧
    (∀ f : ℤ → ℝ≥0∞, ∫⁻ (D : ℤ), f D ∂(auxProb w X) =
      ∑ D ∈ auxRange X, ENNReal.ofReal (w D) * f D) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℤ → E),
      ∫ (D : ℤ), f D ∂(auxProb w X) = ∑ D ∈ auxRange X, w D • f D

/-- **Round 3b, `DistTools.lean`.** Riemann sums (the discretization in the proof of
Proposition 5.1, replacing tightness in `C([-R, R])`): they converge to the integral for every
function continuous on `[-R, R]`; and for `h e^F` the error is small uniformly over the paths
`F` with `F(0) = 0` and `∫_{-R}^{R} |F'|² ≤ M`, which also satisfy `|F| ≤ √(2RM)` on `[-R, R]`
(`G_{j,X}(1) = 0`, and `DerivSecondMoment` bounds the expected `∫ |∂_t G_{j,X}|²`). -/
def RiemannSumConv : Prop :=
  (∀ (R : ℝ) (f : ℝ → ℂ), 0 < R → ContinuousOn f (Icc (-R) R) →
    Tendsto (fun N : ℕ => riemannSum R N f) atTop (𝓝 (∫ t in (-R)..R, f t))) ∧
  ∀ (R : ℝ) (h : ℝ → ℂ), 0 < R → ContinuousOn h (Icc (-R) R) → ∀ (M ε : ℝ), 0 < ε →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ F F' : ℝ → ℂ, F 0 = 0 →
      (∀ t ∈ Icc (-R) R, HasDerivAt F (F' t) t) → ContinuousOn F' (Icc (-R) R) →
      (∫ t in (-R)..R, ‖F' t‖ ^ (2 : ℕ)) ≤ M →
      ‖(∫ t in (-R)..R, h t * Complex.exp (F t)) -
          riemannSum R N (fun t : ℝ => h t * Complex.exp (F t))‖ ≤ ε ∧
        ∀ t ∈ Icc (-R) R, ‖F t‖ ≤ Real.sqrt (2 * R * M)

/-- **Round 3b, `DistTools.lean`.** `LapPairFunction` for complex-valued `Z` (needed at a complex
index): if `e^{-v} Z(v)` is integrable, then
`∫ Z φ` is the pairing on the line `Re z = 1` of the bilateral transform of `Z`. -/
def LapPairFunctionC : Prop :=
  ∀ Z : ℝ → ℂ, AEStronglyMeasurable Z volume →
    Integrable (fun v : ℝ => (Real.exp (-v) : ℂ) * Z v) volume → ∀ φ : ℝ → ℝ, IsTest φ →
      (∫ v : ℝ, Z v * (φ v : ℂ)) =
        lapPair (fun z : ℂ => ∫ v : ℝ, Complex.exp (-(z * (v : ℂ))) * Z v) 1 φ

/-! ## Block H, `Transform.lean`: (5.9), truncation, prime powers -/

/-- **Round 3b, `Transform.lean`.** For `Re s > 0` the continued Mellin transform of a kernel
combination is its Mellin transform, which converges there. For `Re s ≥ 1` this needs the decay
of `AnalyticHyp.atTop` of every order: `MellinOK` of `MellinOrder.lean` covers only
`-ε < Re s < 1`. -/
def MellinContEq : Prop :=
  ∀ (m : ℕ) (W : KernelData m), W.AnalyticHyp → ∀ (j : Fin m) (c : Fin (W.r j) → ℝ) (s : ℂ),
    0 < s.re →
    MellinConvergent (fun y : ℝ => (W.comb j c y : ℂ)) s ∧
      W.mellinCont j c s = mellin (fun y : ℝ => (W.comb j c y : ℂ)) s

/-- **Round 3b, `Transform.lean`.** (5.9): the truncated coordinate is measurable, and for
`Re z > 0` its bilateral transform converges absolutely and equals
`a^{-q} 𝓜K(az) D_λ(az) B_λ(a)` with `a = 1/T` (substitute `y = n e^{-vT}` in each summand).
At `z = 1` this is the integrability of `e^{-v} Z^{≤Y}(v)` needed for `LapPairFunctionC`.

The kernels are unconstrained on `(-∞, 0]`, so `W.comb j c` itself need not be measurable; the
measurability holds because the arguments `n e^{-vT}` are positive and the kernels restricted to
`Ioi 0` are measurable (continuous off a countable set, `countable_of_pwc`). -/
def BilateralTransform : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), W.AnalyticHyp →
  ∀ (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ), 0 < T →
    Measurable (localZTrunc A W j c q ρ Y T D) ∧
    ∀ z : ℂ, 0 < z.re →
      Integrable (fun v : ℝ => Complex.exp (-(z * (v : ℂ))) * localZTrunc A W j c q ρ Y T D v)
        volume ∧
      (∫ v : ℝ, Complex.exp (-(z * (v : ℂ))) * localZTrunc A W j c q ρ Y T D v) =
        ((1 / T : ℝ) : ℂ) ^ (-q) * W.mellinCont j c (((1 / T : ℝ) : ℂ) * z) *
          (dirPoly Y (A.lam j) D (((1 / T : ℝ) : ℂ) * z) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ))

/-- **Round 3b, `Transform.lean`.** Truncation in the proof of Proposition 5.3: the series
`U_{j,K,χ_D}(x)` converges absolutely for every `x > 0`, so `localZ` is measurable; and for an
admissible `T`, `Y = cutoffY X` and any `d`, `Z - Z^{≤Y} → 0` uniformly in `D` and `v ≤ d`
(`e^{dT} ≤ Y^{1/2}` eventually, the decay of the kernels, `|λ_j|, |ρ| ≤ d_{H+1}`). As in
`BilateralTransform`, measurability goes through the kernels restricted to `Ioi 0`, and the
partial sums converge at every `v`. -/
def TruncationError : Prop :=
  ∀ (m : ℕ) (A : ArithData m) (W : KernelData m), A.Hyp → W.AnalyticHyp →
  ∀ (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ), IsDirichletInverse (A.lam j) ρ →
    (∀ (χ : ℕ → ℤ) (x : ℝ), (∀ n : ℕ, |χ n| ≤ 1) → 0 < x →
      Summable (fun n : ℕ => A.lam j (n + 1) * (χ (n + 1) : ℂ) / (Real.sqrt (n + 1 : ℝ) : ℂ) *
        (W.comb j c ((n + 1 : ℝ) * x) : ℂ))) ∧
    (∀ (Y : ℕ) (T : ℝ) (D : ℤ), 0 < T → Measurable (localZ A W j c q ρ Y T D)) ∧
    ∀ (T : ℝ → ℝ) (d : ℝ), Admissible T → ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
      ∀ (D : ℤ) (v : ℝ), v ≤ d →
        ‖localZ A W j c q ρ (cutoffY X) (T X) D v -
          localZTrunc A W j c q ρ (cutoffY X) (T X) D v‖ ≤ ε

/-- **Round 3b, `Transform.lean`.** The prime powers in the proof of Proposition 5.1: with
probability tending to one, uniformly on `|t| ≤ R`, the terms `ℓ ≥ 2` of (5.4) equal
`-(κ_j/2) log(1+it)` up to `ε` (replace `χ_D(p)²` by one using the second bound of (4.1),
extend to all primes, use the third relation of (2.2); the terms `ℓ ≥ 3` are `O(a)`). -/
def PrimePowerTerms : Prop :=
  ∀ (m : ℕ) (A : ArithData m), A.Hyp → ∀ (j : Fin m) (C₀ R : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ),
    Admissible T → (∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ ∀ t ∈ Icc (-R) R,
        ‖primePowerSum A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) +
          ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε), w X D) atTop (𝓝 0)

end

end LocalSigns
