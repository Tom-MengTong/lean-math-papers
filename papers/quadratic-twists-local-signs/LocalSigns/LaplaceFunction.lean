import LocalSigns.Interfaces2

/-!
# Pairings and functions; algebraic rules of the pairing (stage 2)

The `LaplaceFunction.lean` targets of `Interfaces2.lean`:

* `testClosure : TestClosure`.
* `lapPairAlgebra : LapPairAlgebra`. Integration by parts with compact support gives
  `Λ_{φ'}(z) = -z Λ_φ(z)` (`LaplaceFunction.testLaplace_deriv`); translation invariance of
  Lebesgue measure gives `Λ_{φ(·+b)}(z) = e^{-bz} Λ_φ(z)` (`LaplaceFunction.testLaplace_translate`).
  The two `lapPair` identities then follow from equality of the integrands (`integral_neg`), with
  no integrability hypothesis.
* `lapPairLinear : LapPairIntegrable → LapPairLinear`.
* `lapPairFunction : TestLaplaceDecay → LapPairFunction` (the paper, proof of
  Proposition 5.3, the step after (5.9): integrating in `t` recovers the integral against `φ`,
  also for a discontinuous kernel). With `f(u) = e^{-u} Z(u)` (integrable) and `g(v) = e^v φ(v)`
  (`LaplaceFunction.expMul`), on `z = 1 + it` one has `G(z) = ∫ f(u) e^{-itu} du` and
  `Λ_φ(z) = ∫ g(v) e^{itv} dv = (𝓕⁻ g)(t/2π)` (`LaplaceFunction.testLaplace_eq_fourierInv`,
  mathlib normalization `e^{±2πixξ}`). `TestLaplaceDecay` with `k = 2` makes `t ↦ Λ_φ(1+it)`
  integrable, so `(t, u) ↦ e^{-(1+it)u} Z(u) Λ_φ(1+it)` is integrable on `ℝ²` (its norm is
  `|f(u)| |Λ_φ(1+it)|`). Fubini, then Fourier inversion `𝓕 (𝓕⁻ g) = g` after the substitution
  `t = 2πξ` (`LaplaceFunction.integral_exp_mul_testLaplace`), give
  `(1/2π) ∫ G(1+it) Λ_φ(1+it) dt = ∫ f g = ∫ Z φ`.

## `LapPairReal`: the first version of the interface was false

In the unrestricted version the interface `LapPairReal` asserted its conclusion for every real `η`, but its
hypothesis constrains `F` only on `Re z > 0`; on a line `Re z = η ≤ 0` the function `F` is
arbitrary. That version is recorded here as `LaplaceFunction.LapPairRealAllLines`, and
`LaplaceFunction.not_lapPairRealAllLines` proves its negation: take `η = 0`, a bump `φ ≥ 0` with
`∫ φ > 0` (so `Λ_φ(0) ≠ 0`, hence `Λ_φ(it) ≠ 0` for `|t| < δ` by continuity), and
`F(z) = i / Λ_φ(z)` if `Re z ≤ 0` and `|Im z| < δ`, `F(z) = 0` otherwise. Then `F` satisfies the
hypothesis (it vanishes on `Re z > 0`) while `lapPair F 0 φ = (1/2π) · 2δ · i`, whose imaginary
part is `δ/π ≠ 0`.

The interface was then corrected by adding `0 < η →` (the design only uses lines `Re z = η > 0`).
Proved:
* `lapPairReal : LapPairReal` (the corrected interface), from
  `LaplaceFunction.lapPairReal_of_pos`;
* `LaplaceFunction.lapPair_im_eq_zero_of_line`: the pairing on any line `Re z = η` is real when
  `F(z̄) = conj F(z)` holds on that line.

The counterexample was found by the agent that wrote this file; the correction of the interface,
the definition `LapPairRealAllLines` and the theorem `lapPairReal` were added at integration.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal FourierTransform

noncomputable section

namespace LaplaceFunction

/-- The integrand of `Λ_φ(z)` is integrable when `φ` is continuous with compact support. -/
lemma integrable_laplace_integrand {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (z : ℂ) : Integrable (fun v : ℝ => Complex.exp (z * (v : ℂ)) * (φ v : ℂ)) volume := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (hφs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_left

/-- `d/dv e^{zv} = z e^{zv}` along the real line. -/
lemma hasDerivAt_cexp_mul (z : ℂ) (x : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.exp (z * (v : ℂ))) (z * Complex.exp (z * (x : ℂ))) x := by
  have h := (((hasDerivAt_id (x : ℂ)).const_mul z).cexp).comp_ofReal
  simpa [mul_comm] using h

/-- Integration by parts: `Λ_{φ'}(z) = -z Λ_φ(z)`. -/
lemma testLaplace_deriv {φ : ℝ → ℝ} (hφ : IsTest φ) (z : ℂ) :
    testLaplace (deriv φ) z = -(z * testLaplace φ z) := by
  obtain ⟨hs, hc⟩ := hφ
  have hd : Differentiable ℝ φ := hs.differentiable (by simp)
  have hdc : Continuous (deriv φ) := hs.continuous_deriv (by simp)
  have hw : ∀ x : ℝ, HasDerivAt (fun v : ℝ => (φ v : ℂ)) ((deriv φ x : ℝ) : ℂ) x :=
    fun (x : ℝ) => (hd x).hasDerivAt.ofReal_comp
  have h1 : Integrable ((fun v : ℝ => Complex.exp (z * (v : ℂ))) *
      (fun v : ℝ => ((deriv φ v : ℝ) : ℂ))) volume :=
    integrable_laplace_integrand hdc hc.deriv z
  have h2 : Integrable ((fun v : ℝ => z * Complex.exp (z * (v : ℂ))) *
      (fun v : ℝ => (φ v : ℂ))) volume := by
    have := (integrable_laplace_integrand hs.continuous hc z).const_mul z
    refine this.congr (Eventually.of_forall fun (v : ℝ) => ?_)
    simp only [Pi.mul_apply]
    ring
  have h3 : Integrable ((fun v : ℝ => Complex.exp (z * (v : ℂ))) *
      (fun v : ℝ => (φ v : ℂ))) volume :=
    integrable_laplace_integrand hs.continuous hc z
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun (x : ℝ) _ => hasDerivAt_cexp_mul z x) (fun (x : ℝ) _ => hw x) h1 h2 h3
  unfold testLaplace
  rw [key, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun (v : ℝ) => ?_)
  simp only
  ring

/-- Translation: `Λ_{φ(·+b)}(z) = e^{-bz} Λ_φ(z)` (for every `φ`). -/
lemma testLaplace_translate (φ : ℝ → ℝ) (b : ℝ) (z : ℂ) :
    testLaplace (fun v : ℝ => φ (v + b)) z =
      Complex.exp (-((b : ℂ) * z)) * testLaplace φ z := by
  unfold testLaplace
  rw [← integral_const_mul]
  have h : ∀ v : ℝ, Complex.exp (z * (v : ℂ)) * (φ (v + b) : ℂ) =
      (fun w : ℝ => Complex.exp (-((b : ℂ) * z)) * (Complex.exp (z * (w : ℂ)) * (φ w : ℂ)))
        (v + b) := by
    intro v
    simp only [Complex.ofReal_add]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [h]
  exact integral_add_right_eq_self (μ := volume)
    (fun w : ℝ => Complex.exp (-((b : ℂ) * z)) * (Complex.exp (z * (w : ℂ)) * (φ w : ℂ))) b

/-- `Λ_φ(z̄) = conj Λ_φ(z)`, since `φ` is real (for every `φ`). -/
lemma testLaplace_conj (φ : ℝ → ℝ) (z : ℂ) :
    testLaplace φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (testLaplace φ z) := by
  unfold testLaplace
  rw [← integral_conj]
  congr 1
  ext v
  simp [map_mul, ← Complex.exp_conj]

/-- `Λ_{φ + rψ} = Λ_φ + r Λ_ψ`. -/
lemma testLaplace_add_smul {φ ψ : ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) (r : ℝ) (z : ℂ) :
    testLaplace (fun v : ℝ => φ v + r * ψ v) z = testLaplace φ z + (r : ℂ) * testLaplace ψ z := by
  unfold testLaplace
  rw [← integral_const_mul, ← integral_add
    (integrable_laplace_integrand hφ.1.continuous hφ.2 z)
    ((integrable_laplace_integrand hψ.1.continuous hψ.2 z).const_mul (r : ℂ))]
  refine integral_congr_ae (Eventually.of_forall fun (v : ℝ) => ?_)
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The pairing on the line `Re z = η` is real if `F(z̄) = conj F(z)` on that line. No
integrability is needed. -/
lemma lapPair_im_eq_zero_of_line {F : ℂ → ℂ} {η : ℝ}
    (hF : ∀ t : ℝ, F ((starRingEnd ℂ) ((η : ℂ) + (t : ℂ) * I)) =
      (starRingEnd ℂ) (F ((η : ℂ) + (t : ℂ) * I)))
    (φ : ℝ → ℝ) : (lapPair F η φ).im = 0 := by
  set h : ℝ → ℂ := fun t : ℝ =>
    F ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I) with hh
  have hneg : ∀ t : ℝ, h (-t) = (starRingEnd ℂ) (h t) := by
    intro t
    have hc : (starRingEnd ℂ) ((η : ℂ) + (t : ℂ) * I) = (η : ℂ) + ((-t : ℝ) : ℂ) * I := by
      simp [Complex.conj_ofReal]
    simp only [hh, map_mul]
    rw [← hc, hF t, testLaplace_conj]
  have hint : (starRingEnd ℂ) (∫ t : ℝ, h t) = ∫ t : ℝ, h t := by
    rw [← integral_conj]
    calc ∫ t : ℝ, (starRingEnd ℂ) (h t) = ∫ t : ℝ, h (-t) := by
          refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
          exact (hneg t).symm
      _ = ∫ t : ℝ, h t := integral_neg_eq_self h volume
  have him : (∫ t : ℝ, h t).im = 0 := Complex.conj_eq_iff_im.1 hint
  have hcoef : (1 / (2 * (π : ℂ)) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; ring
  unfold lapPair
  rw [hcoef, Complex.im_ofReal_mul]
  change 1 / (2 * π) * (∫ t : ℝ, h t).im = 0
  rw [him, mul_zero]

/-- `F(z̄) = conj F(z)` on `Re z > 0` makes the pairing real on every line `Re z = η > 0`. -/
lemma lapPair_im_eq_zero {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.re → F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z))
    (φ : ℝ → ℝ) {η : ℝ} (hη : 0 < η) : (lapPair F η φ).im = 0 :=
  lapPair_im_eq_zero_of_line (fun (t : ℝ) => hF _ (by simp [hη])) φ

/-- The pairing is real on vertical lines with positive real part. -/
theorem lapPairReal_of_pos :
    ∀ F : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)) →
      ∀ φ : ℝ → ℝ, IsTest φ → ∀ η : ℝ, 0 < η → (lapPair F η φ).im = 0 := by
  intro F hF φ _ η hη
  exact lapPair_im_eq_zero hF φ hη

/-- `g(v) = e^v φ(v)`, as a complex function. -/
def expMul (φ : ℝ → ℝ) (v : ℝ) : ℂ := ((Real.exp v * φ v : ℝ) : ℂ)

/-- `e^v φ(v)` is continuous. -/
lemma expMul_continuous {φ : ℝ → ℝ} (hφ : IsTest φ) : Continuous (expMul φ) := by
  have := hφ.1.continuous
  unfold expMul
  fun_prop

/-- `e^v φ(v)` is integrable (continuous with compact support). -/
lemma expMul_integrable {φ : ℝ → ℝ} (hφ : IsTest φ) : Integrable (expMul φ) volume := by
  refine (expMul_continuous hφ).integrable_of_hasCompactSupport ?_
  have h : HasCompactSupport (fun v : ℝ => Real.exp v * φ v) := hφ.2.mul_left
  exact h.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

/-- On a vertical line, `t ↦ Λ_φ(η + it)` is continuous. -/
lemma continuous_testLaplace_line {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (η : ℝ) : Continuous (fun t : ℝ => testLaplace φ ((η : ℂ) + (t : ℂ) * I)) := by
  unfold testLaplace
  refine continuous_of_dominated
    (bound := fun v : ℝ => ‖Complex.exp ((η : ℂ) * (v : ℂ)) * (φ v : ℂ)‖) ?_ ?_ ?_ ?_
  · intro t
    exact (integrable_laplace_integrand hφc hφs _).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun (v : ℝ) => le_of_eq ?_
    simp only [norm_mul, Complex.norm_exp]
    congr 2
    simp
  · exact (integrable_laplace_integrand hφc hφs _).norm
  · exact Eventually.of_forall fun (v : ℝ) => by fun_prop

/-- The decay of `Λ_φ` on the line `Re z = 1`, from `TestLaplaceDecay` with `k = 2`. -/
lemma exists_bound_line_one (hdec : TestLaplaceDecay) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖testLaplace φ (1 + (t : ℂ) * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨B, hB⟩ := hφ.2.isCompact.bddAbove
  obtain ⟨C, hC⟩ := hdec φ hφ B (fun (x : ℝ) hx => hB hx) 2
  refine ⟨|C| * Real.exp B, fun (t : ℝ) => ?_⟩
  have hz : 0 ≤ (1 + (t : ℂ) * I).re := by simp
  have h1 := hC _ hz
  have hre : (1 + (t : ℂ) * I).re = 1 := by simp
  rw [hre, one_mul] at h1
  have hnorm : |t| ≤ ‖(1 + (t : ℂ) * I)‖ := by
    have := Complex.abs_im_le_norm (1 + (t : ℂ) * I)
    simpa using this
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hden : 1 + t ^ 2 ≤ (1 + ‖(1 + (t : ℂ) * I)‖) ^ 2 := by
    nlinarith [abs_nonneg t, sq_abs t]
  calc ‖testLaplace φ (1 + (t : ℂ) * I)‖
      ≤ C * Real.exp B / (1 + ‖(1 + (t : ℂ) * I)‖) ^ 2 := h1
    _ ≤ |C| * Real.exp B / (1 + ‖(1 + (t : ℂ) * I)‖) ^ 2 := by
        gcongr
        exact le_abs_self C
    _ ≤ |C| * Real.exp B / (1 + t ^ 2) := by gcongr
    _ = |C| * Real.exp B * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]

/-- On `Re z = 1`, `Λ_φ` is the inverse Fourier transform of `e^v φ(v)` (mathlib normalization). -/
lemma testLaplace_eq_fourierInv (φ : ℝ → ℝ) (x : ℝ) :
    testLaplace φ (1 + ((2 * π * x : ℝ) : ℂ) * I) = 𝓕⁻ (expMul φ) x := by
  rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]
  unfold testLaplace
  refine integral_congr_ae (Eventually.of_forall fun (v : ℝ) => ?_)
  simp only [expMul, smul_eq_mul]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Fourier inversion on the line `Re z = 1`:
`∫ e^{-itu} Λ_φ(1+it) dt = 2π e^u φ(u)`. -/
lemma integral_exp_mul_testLaplace {φ : ℝ → ℝ} (hφ : IsTest φ)
    (hLi : Integrable (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I)) volume) (u : ℝ) :
    ∫ t : ℝ, Complex.exp (-((t : ℂ) * (u : ℂ) * I)) * testLaplace φ (1 + (t : ℂ) * I) =
      (2 * π : ℂ) * expMul φ u := by
  have hFi : Integrable (𝓕 (expMul φ)) volume := by
    have h : 𝓕 (expMul φ) = fun w : ℝ => testLaplace φ (1 + (((-(2 * π)) * w : ℝ) : ℂ) * I) := by
      ext w
      rw [show ((-(2 * π)) * w : ℝ) = 2 * π * (-w) by ring, testLaplace_eq_fourierInv,
        fourierInv_eq_fourier_neg, neg_neg]
    rw [h]
    exact hLi.comp_mul_left' (by have := Real.pi_pos; linarith)
  have hinv := congrFun (Continuous.fourier_fourierInv_eq (expMul_continuous hφ)
    (expMul_integrable hφ) hFi) u
  rw [fourier_real_eq_integral_exp_smul] at hinv
  have h2 := Measure.integral_comp_mul_left (fun t : ℝ =>
    Complex.exp (-((t : ℂ) * (u : ℂ) * I)) * testLaplace φ (1 + (t : ℂ) * I)) (2 * π)
  have h3 : ∫ x : ℝ, Complex.exp (-(((2 * π * x : ℝ) : ℂ) * (u : ℂ) * I)) *
      testLaplace φ (1 + ((2 * π * x : ℝ) : ℂ) * I) = expMul φ u := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun (x : ℝ) => ?_)
    dsimp only
    rw [testLaplace_eq_fourierInv, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [h3] at h2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.2 hpi), Complex.real_smul] at h2
  have hc : (2 * π : ℂ) * (((2 * π)⁻¹ : ℝ) : ℂ) = 1 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h2, ← mul_assoc, hc, one_mul]

/-- A test function: a smooth bump equal to `1` on `[-1, 1]` and supported in `(-2, 2)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump is a test function. -/
lemma isTest_bump : IsTest (fun v : ℝ => bump v) := ⟨bump.contDiff, bump.hasCompactSupport⟩

/-- The first version of `LapPairReal`: the conclusion for every real `η`.
It is false; see `not_lapPairRealAllLines`. -/
def LapPairRealAllLines : Prop :=
  ∀ F : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)) →
    ∀ φ : ℝ → ℝ, IsTest φ → ∀ η : ℝ, (lapPair F η φ).im = 0

/-- `LapPairRealAllLines` fails on the line `Re z = 0`, where its hypothesis on `F` says nothing:
take `F(it) = i / Λ_φ(it)` for small `|t|` and `F = 0` elsewhere. -/
theorem not_lapPairRealAllLines : ¬ LapPairRealAllLines := by
  intro h
  set φ : ℝ → ℝ := fun v : ℝ => bump v
  have hφ : IsTest φ := isTest_bump
  have hcont : Continuous (fun t : ℝ => testLaplace φ (((0 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    continuous_testLaplace_line hφ.1.continuous hφ.2 0
  have h0 : testLaplace φ (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) ≠ 0 := by
    have hpos : 0 < ∫ v : ℝ, φ v := bump.integral_pos
    unfold testLaplace
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal]
    exact_mod_cast hpos.ne'
  obtain ⟨δ, hδ, hne⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| < δ → testLaplace φ (((0 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    have hev := (hcont.continuousAt (x := 0)).eventually_ne h0
    rcases Metric.eventually_nhds_iff.1 hev with ⟨ε, hε, hball⟩
    exact ⟨ε, hε, fun (t : ℝ) ht => hball (by simpa [Real.dist_eq] using ht)⟩
  set F : ℂ → ℂ := fun z : ℂ =>
    if z.re ≤ 0 ∧ |z.im| < δ then I * (testLaplace φ z)⁻¹ else 0 with hFdef
  have hF : ∀ z : ℂ, 0 < z.re → F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z) := by
    intro z hz
    have h1 : ¬ ((starRingEnd ℂ) z).re ≤ 0 := by simp only [Complex.conj_re]; linarith
    have h2 : ¬ z.re ≤ 0 := by linarith
    simp only [hFdef, h1, h2, false_and, ite_false, map_zero]
  have hreal := h F hF φ hφ 0
  have hint : (fun t : ℝ => F (((0 : ℝ) : ℂ) + (t : ℂ) * I) *
      testLaplace φ (((0 : ℝ) : ℂ) + (t : ℂ) * I)) = (Ioo (-δ) δ).indicator (fun _ : ℝ => I) := by
    ext t
    have hre : (((0 : ℝ) : ℂ) + (t : ℂ) * I).re = 0 := by simp
    have him : (((0 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
    by_cases ht : |t| < δ
    · have hmem : t ∈ Ioo (-δ) δ := abs_lt.1 ht
      simp only [hFdef, hre, him, le_refl, ht, and_self, ite_true, indicator_of_mem hmem]
      rw [mul_assoc, inv_mul_cancel₀ (hne t ht), mul_one]
    · have hmem : t ∉ Ioo (-δ) δ := fun hm => ht (abs_lt.2 hm)
      simp only [hFdef, hre, him, le_refl, ht, and_false, ite_false, zero_mul,
        indicator_of_notMem hmem]
  unfold lapPair at hreal
  rw [hint, integral_indicator_const _ measurableSet_Ioo] at hreal
  have hvol : volume.real (Ioo (-δ) δ) = 2 * δ := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol] at hreal
  have hcoef : (1 / (2 * (π : ℂ)) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; ring
  rw [hcoef, Complex.im_ofReal_mul, Complex.real_smul, Complex.im_ofReal_mul, Complex.I_im,
    mul_one] at hreal
  have hpi := Real.pi_pos
  have : 0 < 1 / (2 * π) * (2 * δ) := by positivity
  linarith

end LaplaceFunction

open LaplaceFunction

/-- The corrected interface `LapPairReal` (with `0 < η`); added at integration. -/
theorem lapPairReal : LapPairReal := lapPairReal_of_pos

theorem testClosure : TestClosure := by
  intro φ hφ
  obtain ⟨hs, hc⟩ := hφ
  refine ⟨⟨(contDiff_infty_iff_deriv.1 hs).2, hc.deriv⟩, fun (b : ℝ) => ?_, fun (t : ℝ) => ?_,
    fun (c : ℝ) => ?_, fun (ψ : ℝ → ℝ) hψ => ?_⟩
  · exact ⟨hs.comp (contDiff_id.add contDiff_const), hc.comp_homeomorph (Homeomorph.addRight b)⟩
  · exact ⟨hs.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft t)⟩
  · exact ⟨contDiff_const.mul hs, hc.mul_left⟩
  · exact ⟨hs.add hψ.1, hc.add hψ.2⟩

theorem lapPairAlgebra : LapPairAlgebra := by
  intro φ hφ
  refine ⟨testLaplace_deriv hφ, testLaplace_translate φ, fun (F : ℂ → ℂ) (η : ℝ) => ?_,
    fun (F : ℂ → ℂ) (η b : ℝ) => ?_⟩
  · unfold lapPair
    simp_rw [testLaplace_deriv hφ]
    rw [← mul_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
    simp only
    ring
  · unfold lapPair
    simp_rw [testLaplace_translate φ b]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
    simp only
    ring

theorem lapPairLinear (hint : LapPairIntegrable) : LapPairLinear := by
  intro F G hF hG φ ψ hφ hψ η hη c r
  have hIF := hint F hF φ hφ η hη
  have hIG := hint G hG φ hφ η hη
  have hIψ := hint F hF ψ hψ η hη
  constructor
  · unfold lapPair
    have h : (∫ t : ℝ, (F ((η : ℂ) + (t : ℂ) * I) + c * G ((η : ℂ) + (t : ℂ) * I)) *
        testLaplace φ ((η : ℂ) + (t : ℂ) * I)) =
        (∫ t : ℝ, F ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I)) +
          c * ∫ t : ℝ, G ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I) := by
      rw [← integral_const_mul, ← integral_add hIF (hIG.const_mul c)]
      refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
      simp only
      ring
    rw [h]
    ring
  · unfold lapPair
    simp_rw [testLaplace_add_smul hφ hψ r]
    have h : (∫ t : ℝ, F ((η : ℂ) + (t : ℂ) * I) * (testLaplace φ ((η : ℂ) + (t : ℂ) * I) +
        (r : ℂ) * testLaplace ψ ((η : ℂ) + (t : ℂ) * I))) =
        (∫ t : ℝ, F ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I)) +
          (r : ℂ) * ∫ t : ℝ, F ((η : ℂ) + (t : ℂ) * I) * testLaplace ψ ((η : ℂ) + (t : ℂ) * I) := by
      rw [← integral_const_mul, ← integral_add hIF (hIψ.const_mul (r : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
      simp only
      ring
    rw [h]
    ring

theorem lapPairFunction (hdec : TestLaplaceDecay) : LapPairFunction := by
  intro Z hZ hf φ hφ
  have hLc : Continuous (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I)) := by
    simpa using continuous_testLaplace_line hφ.1.continuous hφ.2 1
  obtain ⟨C, hC⟩ := exists_bound_line_one hdec hφ
  have hLi : Integrable (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I)) volume :=
    (integrable_inv_one_add_sq.const_mul C).mono' hLc.aestronglyMeasurable
      (Eventually.of_forall hC)
  set K : ℝ → ℝ → ℂ := fun (t : ℝ) (u : ℝ) =>
    Complex.exp (-((1 + (t : ℂ) * I) * (u : ℂ))) * (Z u : ℂ) *
      testLaplace φ (1 + (t : ℂ) * I) with hKdef
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hprod := hLi.norm.mul_prod hf.norm
    refine hprod.mono' ?_ (Eventually.of_forall fun ((t, u) : ℝ × ℝ) => le_of_eq ?_)
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          Complex.exp (-((1 + (p.1 : ℂ) * I) * (p.2 : ℂ)))) (volume.prod volume) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-((1 + (p.1 : ℂ) * I) * (p.2 : ℂ)))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((Z p.2 : ℝ) : ℂ)) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hZ).comp_snd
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
      ((Real.exp (-u) * Z u : ℝ) : ℂ) * ((2 * π : ℂ) * expMul φ u) := by
    intro u
    rw [← integral_exp_mul_testLaplace hφ hLi u, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
    simp only [hKdef]
    rw [show -((1 + (t : ℂ) * I) * (u : ℂ)) = -(u : ℂ) + -((t : ℂ) * (u : ℂ) * I) by ring,
      Complex.exp_add]
    push_cast
    ring
  unfold lapPair
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_one]
  calc (∫ v : ℝ, ((Z v * φ v : ℝ) : ℂ)) = (1 / (2 * π : ℂ)) * ∫ u : ℝ, ∫ t : ℝ, K t u := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
        dsimp only
        rw [hinner u]
        have hexp : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        have key : ((Z u * φ u : ℝ) : ℂ) =
            ((Real.exp (-u) * Real.exp u : ℝ) : ℂ) * ((Z u : ℂ) * (φ u : ℂ)) := by
          rw [hexp]
          push_cast
          ring
        rw [key]
        simp only [expMul, Complex.ofReal_mul]
        field_simp
    _ = (1 / (2 * π : ℂ)) * ∫ t : ℝ, ∫ u : ℝ, K t u := by
        rw [integral_integral_swap hK]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
        simp only [hKdef]
        rw [integral_mul_const]

end

end LocalSigns
