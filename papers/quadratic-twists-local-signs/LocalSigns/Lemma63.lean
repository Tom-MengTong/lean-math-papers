import LocalSigns.Interfaces4b

/-!
# Lemma 6.3 in terms of mollified norms

The direction is measurable with respect to the past. Conditional Gaussian
estimates for the fresh noise exclude bounded mollified norms. See
`Stage4b.lean` for the application of Lemma 6.2 and the final assembly.
-/

set_option autoImplicit false

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

namespace Lemma63

noncomputable section

/-! ## Notation -/

/-- The point `1 + iτ` of the line `Re z = 1`. -/
def lineZ (τ : ℝ) : ℂ := ((1 : ℝ) : ℂ) + (τ : ℂ) * I

lemma lineZ_re (τ : ℝ) : (lineZ τ).re = 1 := by simp [lineZ]

lemma continuous_lineZ : Continuous lineZ := by
  unfold lineZ
  fun_prop

lemma measurable_lineZ : Measurable lineZ := continuous_lineZ.measurable

/-- `ψ_n(t - ·)` with `ψ_n(s) = 2^n ψ(2^n s)`. -/
def moll (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ → ℝ :=
  fun s : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - s))

lemma isTest_moll {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) (t : ℝ) : IsTest (moll ψ n t) := by
  refine ⟨?_, ?_⟩
  · unfold moll
    exact contDiff_const.mul (hψ.1.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  · have hK : IsCompact ((fun w : ℝ => t - w / (2 : ℝ) ^ n) '' tsupport ψ) :=
      hψ.2.isCompact.image (by fun_prop)
    refine HasCompactSupport.intro hK fun (s : ℝ) (hs : s ∉ _) => ?_
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hn : (2 : ℝ) ^ n * (t - s) ∉ tsupport ψ := by
      intro (h : (2 : ℝ) ^ n * (t - s) ∈ tsupport ψ)
      refine hs ⟨(2 : ℝ) ^ n * (t - s), h, ?_⟩
      field_simp
      ring
    simp only [moll]
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]

lemma moll_shift (ψ : ℝ → ℝ) (n : ℕ) (t u : ℝ) :
    (fun v : ℝ => moll ψ n t (v + u)) = moll ψ n (t - u) := by
  funext (v : ℝ)
  simp only [moll]
  ring_nf

/-- `Λ_{ψ_n(t - ·)}(1 + iτ)`. -/
def lam (ψ : ℝ → ℝ) (n : ℕ) (t τ : ℝ) : ℂ := testLaplace (moll ψ n t) (lineZ τ)

/-- A parametric integral of a jointly measurable function is measurable. -/
lemma measurable_integral_param {β : Type*} [MeasurableSpace β] (f : β → ℝ → ℂ)
    (hf : Measurable (fun q : β × ℝ => f q.1 q.2)) : Measurable (fun b : β => ∫ τ : ℝ, f b τ) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

lemma measurable_lam {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => lam ψ n p.1 p.2) := by
  have h := measurable_integral_param
    (fun (p : ℝ × ℝ) (v : ℝ) => Complex.exp (lineZ p.2 * (v : ℂ)) *
      (((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (p.1 - v)) : ℝ) : ℂ)) ?_
  · exact h
  · have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => Complex.exp (lineZ q.1.2 * (q.2 : ℂ)) *
        (((2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (q.1.1 - q.2)) : ℝ) : ℂ)) := by
      have := continuous_lineZ
      fun_prop
    exact hc.measurable

/-- `G(z) = ∑_l c_l z^{θ_l} e^{a(z)}`, the index-`j` part of a direction. -/
def gIdx {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ) (z : ℂ) : ℂ :=
  ∑ l : Fin k, c l * (z ^ (θ l : ℂ) * Complex.exp (a z))

/-- The deterministic integrand `c(τ) = (1/2π) G(1+iτ) Λ(1+iτ)` of the new-noise part. -/
def kerC {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ) (ψ : ℝ → ℝ) (n : ℕ) (t τ : ℝ) :
    ℂ :=
  (1 / (2 * π) : ℂ) * gIdx θ a c (lineZ τ) * lam ψ n t τ

/-- The new-noise part `∑_j Re ∫ c_j(τ) Q''_j(1+iτ) dτ` of `(Y * ψ_n)(t)`. -/
def futP {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ) (a : Fin m → ℂ → ℂ)
    (c : (j : Fin m) → Fin (r j) → ℂ) (qq : Fin m → ℂ → ℂ) (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, (∫ τ : ℝ, kerC (θ j) (a j) (c j) ψ n t τ * qq j (lineZ τ)).re

/-- Finite sums of admissible functions are admissible. -/
lemma admissible_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, LaplaceAdmissible (F i)) :
    LaplaceAdmissible (fun z : ℂ => ∑ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using Split.admissible_const 0
  | insert i s hi ih =>
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 := ih fun (k : ι) (hk : k ∈ s) => hF k (Finset.mem_insert_of_mem hk)
    have e : (fun z : ℂ => ∑ k ∈ insert i s, F k z) = fun z : ℂ => F i z + ∑ k ∈ s, F k z := by
      funext (z : ℂ)
      rw [Finset.sum_insert hi]
    rw [e]
    exact Split.admissible_add h1 h2

lemma admissible_gIdx {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ)
    (ha : ∀ l : Fin k, LaplaceAdmissible (fun z : ℂ => z ^ (θ l : ℂ) * Complex.exp (a z))) :
    LaplaceAdmissible (gIdx θ a c) := by
  have h := admissible_sum Finset.univ
    (fun (l : Fin k) (z : ℂ) => c l * (z ^ (θ l : ℂ) * Complex.exp (a z)))
    fun (l : Fin k) _ => Split.admissible_mul (Split.admissible_const (c l)) (ha l)
  exact h


/-! ## The kernel of the new-noise part -/

/-- The kernel `κ(u) = ∫ c(τ) e^{-(1+iτ)u} 1_S(u)/√u dτ` given by stochastic Fubini. -/
def kerK {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ) (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (S : Set ℝ) (u : ℝ) : ℂ :=
  ∫ τ : ℝ, kerC θ a c ψ n t τ * qKernelOn S (lineZ τ) u

/-- Translation is multiplication by `e^{-uz}`: `κ(u) = 1_S(u) u^{-1/2} (u_G * ψ_n)(t - u)`. -/
lemma kerK_eq {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ) {ψ : ℝ → ℝ} (hψ : IsTest ψ)
    (n : ℕ) (t : ℝ) (S : Set ℝ) (u : ℝ) :
    kerK θ a c ψ n t S u = S.indicator (fun u : ℝ =>
      ((Real.sqrt u : ℝ) : ℂ)⁻¹ * lapPair (gIdx θ a c) 1 (moll ψ n (t - u))) u := by
  by_cases hu : u ∈ S
  · rw [indicator_of_mem hu, ← moll_shift,
      ← (lapPairAlgebra (moll ψ n t) (isTest_moll hψ n t)).2.2.2 (gIdx θ a c) 1 u]
    unfold kerK lapPair
    have e : ∀ τ : ℝ, kerC θ a c ψ n t τ * qKernelOn S (lineZ τ) u =
        ((Real.sqrt u : ℝ) : ℂ)⁻¹ * ((1 / (2 * π) : ℂ) *
          (Complex.exp (-((u : ℂ) * lineZ τ)) * gIdx θ a c (lineZ τ) *
            testLaplace (moll ψ n t) (lineZ τ))) := by
      intro (τ : ℝ)
      simp only [kerC, lam, qKernelOn, indicator_of_mem hu, qKernel]
      rw [mul_comm (lineZ τ) (u : ℂ)]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_const_mul]
    rfl
  · rw [indicator_of_notMem hu]
    unfold kerK
    simp [qKernelOn, indicator_of_notMem hu]

/-! ## Realness at a real index -/

lemma gIdx_conj {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ)
    (hc : ∀ l : Fin k, (c l).im = 0)
    (ha : ∀ z : ℂ, 0 < z.re → a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (a z)) (z : ℂ)
    (hz : 0 < z.re) : gIdx θ a c ((starRingEnd ℂ) z) = (starRingEnd ℂ) (gIdx θ a c z) := by
  have harg : z.arg ≠ π := by
    intro (h : z.arg = π)
    have := (Complex.arg_eq_pi_iff.1 h).1
    linarith
  unfold gIdx
  rw [map_sum]
  refine Finset.sum_congr rfl fun (l : Fin k) _ => ?_
  have hcl : (starRingEnd ℂ) (c l) = c l := Complex.conj_eq_iff_im.2 (hc l)
  have hθ : (starRingEnd ℂ) ((θ l : ℝ) : ℂ) = ((θ l : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [map_mul, map_mul, hcl, ha z hz, Complex.exp_conj, Complex.conj_cpow z _ harg, hθ]

lemma lapPair_gIdx_im {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ)
    (hc : ∀ l : Fin k, (c l).im = 0)
    (ha : ∀ z : ℂ, 0 < z.re → a ((starRingEnd ℂ) z) = (starRingEnd ℂ) (a z)) (φ : ℝ → ℝ)
    (hφ : IsTest φ) : (lapPair (gIdx θ a c) 1 φ).im = 0 :=
  lapPairReal (gIdx θ a c) (fun (z : ℂ) (hz : 0 < z.re) => gIdx_conj θ a c hc ha z hz) φ hφ 1
    one_pos


/-! ## Variances -/

lemma integral_mul_conj_self_eq (κ : ℝ → ℂ) :
    (∫ u in Ioi (0 : ℝ), κ u * (starRingEnd ℂ) (κ u)) =
      ((∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
  simp only [Complex.mul_conj', Complex.ofReal_pow]

lemma varOne_nonneg {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ) :
    0 ≤ Lemma52.varOne isReal j κ := by
  have h2 : -(∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ)) ≤
      (if isReal j then ∫ u in Ioi (0 : ℝ), κ u * κ u else 0).re := by
    have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) :=
      integral_nonneg fun (u : ℝ) => by positivity
    by_cases hj : isReal j
    · rw [ite_eq_left hj]
      have h3 : ‖∫ u in Ioi (0 : ℝ), κ u * κ u‖ ≤ ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) := by
        calc ‖∫ u in Ioi (0 : ℝ), κ u * κ u‖ ≤ ∫ u in Ioi (0 : ℝ), ‖κ u * κ u‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) := by
              congr 1
              funext (u : ℝ)
              rw [norm_mul, sq]
      have h4 := Complex.abs_re_le_norm (∫ u in Ioi (0 : ℝ), κ u * κ u)
      have h5 := neg_abs_le (∫ u in Ioi (0 : ℝ), κ u * κ u).re
      linarith
    · rw [ite_eq_right hj, Complex.zero_re]
      linarith
  rw [Lemma52.varOne, Complex.add_re, integral_mul_conj_self_eq, Complex.ofReal_re]
  nlinarith

lemma varOne_ge {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ)
    (hreal : isReal j → ∀ u : ℝ, (κ u).im = 0) :
    (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) ≤ Lemma52.varOne isReal j κ := by
  have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) :=
    integral_nonneg fun (u : ℝ) => by positivity
  rw [Lemma52.varOne, Complex.add_re, integral_mul_conj_self_eq, Complex.ofReal_re]
  by_cases hj : isReal j
  · rw [ite_eq_left hj]
    have e : (∫ u in Ioi (0 : ℝ), κ u * κ u) = ((∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
      have hu := hreal hj u
      have hk : κ u = ((κ u).re : ℂ) := by
        apply Complex.ext <;> simp [hu]
      show κ u * κ u = ((‖κ u‖ ^ (2 : ℕ) : ℝ) : ℂ)
      rw [hk]
      simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_pow, sq_abs]
      ring
    rw [e, Complex.ofReal_re]
    nlinarith
  · rw [ite_eq_right hj, Complex.zero_re, add_zero]

/-- The variance of `NoiseGLaw` with `js = id` and `γ = 1` is `∑_j varOne_j`. -/
lemma var_eq_sum {m : ℕ} (isReal : Fin m → Prop) (κs : Fin m → ℝ → ℂ) :
    (∑ i : Fin m, ∑ i' : Fin m, (1 / 2 : ℝ) *
        ((1 : ℂ) * (starRingEnd ℂ) (1 : ℂ) * (if i = i' then
            ∫ u in Ioi (0 : ℝ), κs i u * (starRingEnd ℂ) (κs i' u) else 0) +
          (1 : ℂ) * (1 : ℂ) * (if i = i' ∧ isReal i then
            ∫ u in Ioi (0 : ℝ), κs i u * κs i' u else 0)).re) =
      ∑ j : Fin m, Lemma52.varOne isReal j (κs j) := by
  refine Finset.sum_congr rfl fun (i : Fin m) _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Lemma52.varOne]
  · intro (i' : Fin m) _ (hi' : i' ≠ i)
    have h1 : ¬ (i = i') := fun h : i = i' => hi' h.symm
    simp [h1]
  · intro (h : i ∉ Finset.univ)
    exact absurd (Finset.mem_univ i) h


/-! ## The frozen Gaussian -/

lemma continuous_lam {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) (t : ℝ) : Continuous (lam ψ n t) :=
  (testLaplaceEntire (moll ψ n t) (isTest_moll hψ n t)).continuous.comp continuous_lineZ

lemma continuous_gIdx_line {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ)
    (ha : ∀ l : Fin k, LaplaceAdmissible (fun z : ℂ => z ^ (θ l : ℂ) * Complex.exp (a z))) :
    Continuous (fun τ : ℝ => gIdx θ a c (lineZ τ)) := by
  have h := (admissible_gIdx θ a c ha).1.continuousOn
  refine h.comp_continuous continuous_lineZ fun τ : ℝ => ?_
  show 0 < (lineZ τ).re
  rw [lineZ_re]
  exact one_pos

lemma measurable_qKernelOn_line (S : Set ℝ) (hS : MeasurableSet S) :
    Measurable (Function.uncurry fun (τ : ℝ) (u : ℝ) => qKernelOn S (lineZ τ) u) := by
  have e : (Function.uncurry fun (τ : ℝ) (u : ℝ) => qKernelOn S (lineZ τ) u) =
      fun p : ℝ × ℝ => if p.2 ∈ S then
        Complex.exp (-(lineZ p.1 * (p.2 : ℂ))) / ((Real.sqrt p.2 : ℝ) : ℂ) else 0 := by
    funext (p : ℝ × ℝ)
    simp only [Function.uncurry, qKernelOn, qKernel, Set.indicator_apply]
  rw [e]
  refine Measurable.ite (measurable_snd hS) ?_ measurable_const
  have := measurable_lineZ
  fun_prop

lemma nnnorm_qKernelOn_line (S : Set ℝ) (τ u : ℝ) :
    ‖qKernelOn S (lineZ τ) u‖₊ = ‖qKernelOn S (lineZ 0) u‖₊ := by
  by_cases hu : u ∈ S
  · have h1 : ‖qKernel (lineZ τ) u‖ = ‖qKernel (lineZ 0) u‖ := by
      rw [Split.norm_qKernel, Split.norm_qKernel, lineZ_re, lineZ_re]
    simp only [qKernelOn, indicator_of_mem hu]
    exact NNReal.eq h1
  · simp [qKernelOn, indicator_of_notMem hu]

section Frozen

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
  {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}

/-- Stochastic Fubini for one index, with the past frozen. -/
lemma frozen_fubini (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) {k : ℕ}
    (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ)
    (ha : ∀ l : Fin k, LaplaceAdmissible (fun z : ℂ => z ^ (θ l : ℂ) * Complex.exp (a z)))
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) (t : ℝ) {l rr : ℝ} (hl : 0 < l) (X : ℂ → Ω → ℂ)
    (hXm : Measurable (fun p : Ω × ℂ => X p.2 p.1))
    (hXv : ∀ z : ℂ, 0 < z.re → X z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioo l rr) z)) :
    MemLp (kerK θ a c ψ n t (Ioo l rr)) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (fun x : Ω => ∫ τ : ℝ, kerC θ a c ψ n t τ * X (lineZ τ) x) =ᵐ[μ]
        noiseGval isReal W j (kerK θ a c ψ n t (Ioo l rr)) := by
  have hpos : ∀ τ : ℝ, 0 < (lineZ τ).re := fun τ : ℝ => by rw [lineZ_re]; exact one_pos
  have hkL : ∀ τ : ℝ, MemLp (fun u : ℝ => qKernelOn (Ioo l rr) (lineZ τ) u) 2
      (volume.restrict (Ioi (0 : ℝ))) := fun τ : ℝ =>
    Split.memLp_qKernelOn (Ioo l rr) measurableSet_Ioo l hl
      (fun (u : ℝ) (hu : u ∈ Ioo l rr) => le_of_lt hu.1) (lineZ τ) (hpos τ)
  have hcm : Measurable (kerC θ a c ψ n t) := by
    have h1 := continuous_gIdx_line θ a c ha
    have h2 := continuous_lam hψ n t
    have h3 : Continuous (kerC θ a c ψ n t) := by
      unfold kerC
      exact (continuous_const.mul h1).mul h2
    exact h3.measurable
  have hcint : Integrable (kerC θ a c ψ n t) volume := by
    have h := lapPairIntegrable (gIdx θ a c) (admissible_gIdx θ a c ha) (moll ψ n t)
      (isTest_moll hψ n t) 1 one_pos
    have e : kerC θ a c ψ n t = fun τ : ℝ => (1 / (2 * π) : ℂ) *
        (gIdx θ a c (((1 : ℝ) : ℂ) + (τ : ℂ) * I) *
          testLaplace (moll ψ n t) (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) := by
      funext (τ : ℝ)
      simp only [kerC, lam, lineZ]
      ring
    rw [e]
    exact h.const_mul _
  have hK0 : (∫⁻ u in Ioi (0 : ℝ), (‖qKernelOn (Ioo l rr) (lineZ 0) u‖₊ : ℝ≥0∞) ^ (2 : ℕ)) ^
      (1 / 2 : ℝ) < ∞ := by
    have h := (hkL 0).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hkL 0).aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
    convert h using 1
  have hint : (∫⁻ s : ℝ, (‖kerC θ a c ψ n t s‖₊ : ℝ≥0∞) *
      (∫⁻ u in Ioi (0 : ℝ), (‖qKernelOn (Ioo l rr) (lineZ s) u‖₊ : ℝ≥0∞) ^ (2 : ℕ)) ^
        (1 / 2 : ℝ)) < ∞ := by
    simp_rw [nnnorm_qKernelOn_line (Ioo l rr) _ _]
    rw [lintegral_mul_const' _ _ hK0.ne]
    exact ENNReal.mul_lt_top hcint.2 hK0
  have hXm' : Measurable (fun p : Ω × ℝ => X (lineZ p.2) p.1) :=
    hXm.comp (measurable_fst.prodMk (measurable_lineZ.comp measurable_snd))
  have hXv' : ∀ τ : ℝ, (fun x : Ω => X (lineZ τ) x) =ᵐ[μ]
      noiseGval isReal W j (fun u : ℝ => qKernelOn (Ioo l rr) (lineZ τ) u) :=
    fun τ : ℝ => hXv (lineZ τ) (hpos τ)
  exact stochFubiniDet Ω μ m W hW isReal j (fun (τ : ℝ) (u : ℝ) => qKernelOn (Ioo l rr) (lineZ τ) u)
    (kerC θ a c ψ n t) (fun (τ : ℝ) (x : Ω) => X (lineZ τ) x)
    (measurable_qKernelOn_line (Ioo l rr) measurableSet_Ioo) hcm hkL hint hXm' hXv'

/-- The law of the frozen new-noise part: a centered Gaussian (`noiseGLaw` with several
indices). -/
lemma frozen_law (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (θ : (j : Fin m) → Fin (r j) → ℝ) (a : Fin m → ℂ → ℂ) (c : (j : Fin m) → Fin (r j) → ℂ)
    (ha : ∀ (j : Fin m) (l : Fin (r j)),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (a j z)))
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) (t : ℝ) {l rr : ℝ} (hl : 0 < l)
    (Q : Fin m → ℂ → Ω → ℂ) (hQm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1))
    (hQv : ∀ (j : Fin m) (z : ℂ), 0 < z.re →
      Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioo l rr) z)) :
    HasLaw (fun x : Ω => futP r θ a c (fun (j : Fin m) (z : ℂ) => Q j z x) ψ n t)
      (gaussianReal 0 (Real.toNNReal (∑ j : Fin m,
        Lemma52.varOne isReal j (kerK (θ j) (a j) (c j) ψ n t (Ioo l rr))))) μ := by
  have hF := fun j : Fin m =>
    frozen_fubini hW isReal j (θ j) (a j) (c j) (ha j) hψ n t hl (Q j) (hQm j) (hQv j)
  have hL := noiseGLaw Ω μ m W hW isReal m (fun i : Fin m => i)
    (fun j : Fin m => kerK (θ j) (a j) (c j) ψ n t (Ioo l rr)) (fun _ : Fin m => (1 : ℂ))
    (fun j : Fin m => (hF j).1)
  rw [var_eq_sum] at hL
  refine hL.congr ?_
  filter_upwards [ae_all_iff.2 fun j : Fin m => (hF j).2] with (x : Ω) hx
  simp only [futP, one_mul]
  exact Finset.sum_congr rfl fun (j : Fin m) _ => by rw [hx j]

end Frozen

/-- The variance bound `(1/rr) ∫_{-δ}^{δ} |u * ψ_n|² ≤ ∫_0^∞ |κ|²`. -/
lemma var_lower {k : ℕ} (θ : Fin k → ℝ) (a : ℂ → ℂ) (c : Fin k → ℂ) {ψ : ℝ → ℝ} (hψ : IsTest ψ)
    (n : ℕ) (t δ l rr : ℝ) (hl : 0 < l) (hδ : 0 < δ) (h1 : l ≤ t - δ) (h2 : t + δ < rr)
    (hκ : MemLp (kerK θ a c ψ n t (Ioo l rr)) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (1 / rr) * ∫ v in (-δ)..δ, ‖lapPair (gIdx θ a c) 1 (moll ψ n v)‖ ^ (2 : ℕ) ≤
      ∫ u in Ioi (0 : ℝ), ‖kerK θ a c ψ n t (Ioo l rr) u‖ ^ (2 : ℕ) := by
  set w : ℝ → ℝ := fun v : ℝ => ‖lapPair (gIdx θ a c) 1 (moll ψ n v)‖ ^ (2 : ℕ) with hw
  have hint : IntegrableOn (fun u : ℝ => ‖kerK θ a c ψ n t (Ioo l rr) u‖ ^ (2 : ℕ)) (Ioi 0)
      volume := (memLp_two_iff_integrable_sq_norm hκ.aestronglyMeasurable).1 hκ
  have hsub : Ioc (t - δ) (t + δ) ⊆ Ioi 0 := fun (u : ℝ) (hu : u ∈ Ioc (t - δ) (t + δ)) => by
    show 0 < u
    linarith [hu.1]
  have e1 : ∫ v in (-δ)..δ, w v = ∫ u in (t - δ)..(t + δ), w (t - u) := by
    rw [intervalIntegral.integral_comp_sub_left w t]
    congr 1 <;> ring
  rw [e1, intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
  calc ∫ u in Ioc (t - δ) (t + δ), 1 / rr * w (t - u)
      ≤ ∫ u in Ioc (t - δ) (t + δ), ‖kerK θ a c ψ n t (Ioo l rr) u‖ ^ (2 : ℕ) := by
        refine integral_mono_of_nonneg ?_ (hint.mono_set hsub) ?_
        · refine Eventually.of_forall fun (u : ℝ) => ?_
          have hrr : 0 < rr := by linarith
          show (0 : ℝ) ≤ 1 / rr * w (t - u)
          positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with (u : ℝ)
            (hu : u ∈ Ioc (t - δ) (t + δ))
          have hu0 : 0 < u := hsub hu
          have hul : l < u := by linarith [hu.1]
          have hur : u < rr := by linarith [hu.2]
          rw [kerK_eq θ a c hψ n t (Ioo l rr) u, indicator_of_mem (show u ∈ Ioo l rr from ⟨hul, hur⟩), norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u), mul_pow, inv_pow,
            Real.sq_sqrt hu0.le]
          have hi : 1 / rr ≤ u⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hu0 hur.le
          exact mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖kerK θ a c ψ n t (Ioo l rr) u‖ ^ (2 : ℕ) :=
        setIntegral_mono_set hint (Eventually.of_forall fun (u : ℝ) => by positivity)
          (Eventually.of_forall hsub)



/-- **Step 4, the conditional small-ball bound.** With the past frozen (`a`, `c`, `mean`
deterministic), the probability that `∫_{s₀}^{s₁} |mean(t) + new part(t)| dt ≤ M` is at most
`8M/((s₁-s₀)√(2π)σ)` whenever `σ² ≤ (1/(2rr)) ∫_{-δ}^{δ} |u_{j₀} * ψ_n|²`, for any index `j₀`. -/
lemma frozen_smallBall {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [hμ : IsProbabilityMeasure μ]
    {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ} (hW : IsWhiteNoise μ (2 * m) W)
    (isReal : Fin m → Prop) (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (a : Fin m → ℂ → ℂ) (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r)
    (j₀ : Fin m)
    (ha : ∀ (j : Fin m) (l : Fin (r j)),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (a j z)))
    (hconj : ∀ j : Fin m, isReal j → ∀ z : ℂ, 0 < z.re →
      a j ((starRingEnd ℂ) z) = (starRingEnd ℂ) (a j z))
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) {s₀ s₁ l rr δ M σ : ℝ} (hl : 0 < l) (hδ : 0 < δ)
    (h1 : l ≤ s₀ - δ) (h2 : s₁ + δ < rr) (hs : s₀ < s₁)
    (Q : Fin m → ℂ → Ω → ℂ) (hQm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1))
    (hQv : ∀ (j : Fin m) (z : ℂ), 0 < z.re →
      Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioo l rr) z))
    (mean : ℝ → ℝ) (hmean : Measurable mean)
    (hBm : Measurable (fun p : Ω × ℝ =>
      futP r θ a c (fun (j : Fin m) (z : ℂ) => Q j z p.1) ψ n p.2))
    (hσ : 0 < σ)
    (hσ2 : σ ^ (2 : ℕ) ≤ (1 / (2 * rr)) *
      ∫ v in (-δ)..δ, ‖lapPair (gIdx (θ j₀) (a j₀) (c j₀)) 1 (moll ψ n v)‖ ^ (2 : ℕ)) :
    μ {x : Ω | ∫⁻ t in Icc s₀ s₁,
        (‖mean t + futP r θ a c (fun (j : Fin m) (z : ℂ) => Q j z x) ψ n t‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal M} ≤
      ENNReal.ofReal (8 * M / ((s₁ - s₀) * Real.sqrt (2 * π) * σ)) := by
  refine gaussSmallBall Ω μ hμ
    (fun (t : ℝ) (x : Ω) => futP r θ a c (fun (j : Fin m) (z : ℂ) => Q j z x) ψ n t) mean
    (fun t : ℝ => Real.toNNReal (∑ j : Fin m,
      Lemma52.varOne isReal j (kerK (θ j) (a j) (c j) ψ n t (Ioo l rr))))
    σ s₀ s₁ M hσ hs hBm hmean ?_
  intro (t : ℝ) (ht : t ∈ Icc s₀ s₁)
  refine ⟨frozen_law hW isReal r θ a c ha hψ n t hl Q hQm hQv, ?_⟩
  have hκ := (frozen_fubini hW isReal j₀ (θ j₀) (a j₀) (c j₀) (ha j₀) hψ n t hl (Q j₀) (hQm j₀)
    (hQv j₀)).1
  have hv := var_lower (θ j₀) (a j₀) (c j₀) hψ n t δ l rr hl hδ (by linarith [ht.1])
    (by linarith [ht.2]) hκ
  have hreal : isReal j₀ → ∀ u : ℝ, (kerK (θ j₀) (a j₀) (c j₀) ψ n t (Ioo l rr) u).im = 0 := by
    intro (hj : isReal j₀) (u : ℝ)
    rw [kerK_eq _ _ _ hψ]
    by_cases hu : u ∈ Ioo l rr
    · rw [indicator_of_mem hu, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
        lapPair_gIdx_im (θ j₀) (a j₀) (c j₀) (fun l : Fin (r j₀) => hc j₀ hj l) (hconj j₀ hj)
          _ (isTest_moll hψ n (t - u)), mul_zero]
    · rw [indicator_of_notMem hu, Complex.zero_im]
  have hge := varOne_ge isReal j₀ _ hreal
  have hsum : Lemma52.varOne isReal j₀ (kerK (θ j₀) (a j₀) (c j₀) ψ n t (Ioo l rr)) ≤
      ∑ j : Fin m, Lemma52.varOne isReal j (kerK (θ j) (a j) (c j) ψ n t (Ioo l rr)) :=
    Finset.single_le_sum (f := fun j : Fin m =>
        Lemma52.varOne isReal j (kerK (θ j) (a j) (c j) ψ n t (Ioo l rr)))
      (fun (j : Fin m) _ => varOne_nonneg isReal j _) (Finset.mem_univ j₀)
  have htn := Real.le_coe_toNNReal (∑ j : Fin m,
    Lemma52.varOne isReal j (kerK (θ j) (a j) (c j) ψ n t (Ioo l rr)))
  have e : (1 / (2 * rr)) *
      ∫ v in (-δ)..δ, ‖lapPair (gIdx (θ j₀) (a j₀) (c j₀)) 1 (moll ψ n v)‖ ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ((1 / rr) *
        ∫ v in (-δ)..δ, ‖lapPair (gIdx (θ j₀) (a j₀) (c j₀)) 1 (moll ψ n v)‖ ^ (2 : ℕ)) := by
    ring
  show σ ^ (2 : ℕ) ≤ ((Real.toNNReal (∑ j : Fin m,
    Lemma52.varOne isReal j (kerK (θ j) (a j) (c j) ψ n t (Ioo l rr))) : ℝ≥0) : ℝ)
  linarith


/-! ## From `dirPair`'s coefficients to the polynomial of `Lemma_6_2` -/

/-- The polynomial of index `j`: `∑_l c_l X^{q_l - q_0}`. -/
def idxPoly {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) (q : Fin n → ℤ) : Polynomial ℂ :=
  ∑ l : Fin n, Polynomial.C (c l) * Polynomial.X ^ (q l - q ⟨0, hn⟩).toNat

lemma idxPoly_ne_zero {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) (q : Fin n → ℤ)
    (hq : StrictMono q) (hc : c ≠ 0) : idxPoly hn c q ≠ 0 := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin n, c l₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  have hle : ∀ l : Fin n, q ⟨0, hn⟩ ≤ q l := fun l : Fin n =>
    hq.monotone (show (⟨0, hn⟩ : Fin n) ≤ l from Fin.mk_le_of_le_val (Nat.zero_le _))
  have hinj : ∀ l l' : Fin n,
      (q l - q ⟨0, hn⟩).toNat = (q l' - q ⟨0, hn⟩).toNat → l = l' := by
    intro (l : Fin n) (l' : Fin n) (h : (q l - q ⟨0, hn⟩).toNat = (q l' - q ⟨0, hn⟩).toNat)
    have h1 := hle l
    have h2 := hle l'
    have : q l = q l' := by omega
    exact hq.injective this
  intro (h0 : idxPoly hn c q = 0)
  have hcoeff : (idxPoly hn c q).coeff (q l₀ - q ⟨0, hn⟩).toNat = c l₀ := by
    simp only [idxPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro (l : Fin n) (_ : l ∈ Finset.univ) (hl : l ≠ l₀)
      refine ite_eq_right_iff.2 fun h : (q l₀ - q ⟨0, hn⟩).toNat = (q l - q ⟨0, hn⟩).toNat => ?_
      exact absurd (hinj l₀ l h).symm hl
    · intro (h : l₀ ∉ Finset.univ)
      exact absurd (Finset.mem_univ l₀) h
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact hl₀ hcoeff.symm

lemma idxPoly_eval {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) (q : Fin n → ℤ)
    (hq : StrictMono q) (κ : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ∑ l : Fin n, c l * z ^ ((((q l : ℝ) - κ / 2) : ℝ) : ℂ) =
      (idxPoly hn c q).eval z * z ^ ((((q ⟨0, hn⟩ : ℝ) - κ / 2) : ℝ) : ℂ) := by
  have hle : ∀ l : Fin n, q ⟨0, hn⟩ ≤ q l := fun l : Fin n =>
    hq.monotone (show (⟨0, hn⟩ : Fin n) ≤ l from Fin.mk_le_of_le_val (Nat.zero_le _))
  simp only [idxPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (l : Fin n) (_ : l ∈ Finset.univ) => ?_
  have hsplit : ((((q l : ℝ) - κ / 2) : ℝ) : ℂ) =
      (((q l - q ⟨0, hn⟩).toNat : ℕ) : ℂ) + ((((q ⟨0, hn⟩ : ℝ) - κ / 2) : ℝ) : ℂ) := by
    have hnat : (((q l - q ⟨0, hn⟩).toNat : ℕ) : ℤ) = q l - q ⟨0, hn⟩ :=
      Int.toNat_of_nonneg (sub_nonneg.2 (hle l))
    have hc : (((q l - q ⟨0, hn⟩).toNat : ℕ) : ℂ) = ((q l : ℂ) - (q ⟨0, hn⟩ : ℂ)) := by
      have : ((((q l - q ⟨0, hn⟩).toNat : ℕ) : ℤ) : ℂ) = ((q l - q ⟨0, hn⟩ : ℤ) : ℂ) := by
        rw [hnat]
      push_cast at this
      exact this
    rw [hc]
    push_cast
    ring
  rw [hsplit, Complex.cpow_add _ _ hz, Complex.cpow_natCast]
  ring

/-- The pairing of `∑_l c_l z^{θ_l} F` equals that of `P(z) (z^{θ_0} F)`, the form in
`Lemma_6_2`. -/
lemma lapPair_idxPoly {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) (q : Fin n → ℤ)
    (hq : StrictMono q) (κ : ℝ) (F : ℂ → ℂ) (φ : ℝ → ℝ) :
    lapPair (fun z : ℂ => ∑ l : Fin n, c l * (z ^ ((((q l : ℝ) - κ / 2) : ℝ) : ℂ) * F z)) 1 φ =
      lapPair (fun z : ℂ => (idxPoly hn c q).eval z *
        (z ^ ((((q ⟨0, hn⟩ : ℝ) - κ / 2) : ℝ) : ℂ) * F z)) 1 φ := by
  refine Split.lapPair_congr_line 1 φ fun t : ℝ => ?_
  have hz : (((1 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro (h : (((1 : ℝ) : ℂ) + (t : ℂ) * I) = 0)
    have := congrArg Complex.re h
    simp at this
  have e := idxPoly_eval hn c q hq κ _ hz
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, e]

/-! ## Step 5: the variance tends to infinity -/

/-- **Step 5.** Without an `L²` representative on `(-δ, δ)`, the `L²(-δ, δ)` norms of the
mollified functions tend to infinity (contrapositive of `MollifiedL2Rep`). -/
lemma mollified_tendsto (hm : MollifiedL2Rep) (F : ℂ → ℂ) (hF : LaplaceAdmissible F)
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) (hψ0 : ∀ v : ℝ, 0 ≤ ψ v) (hψ1 : (∫ v : ℝ, ψ v) = 1) {δ : ℝ}
    (hδ : 0 < δ) (hnot : ¬ HasL2RepOn F (-δ) δ) :
    Tendsto (fun n : ℕ => ∫ v in (-δ)..δ, ‖lapPair F 1 (moll ψ n v)‖ ^ (2 : ℕ)) atTop atTop := by
  rw [tendsto_atTop]
  intro (K : ℝ)
  by_contra h
  apply hnot
  refine hm F hF ψ hψ hψ0 hψ1 δ hδ ⟨K, ?_⟩
  exact (Filter.not_eventually.1 h).mono fun (n : ℕ) (hn : ¬ K ≤ _) => le_of_lt (not_le.1 hn)

/-- The small-ball bound tends to `0` as the variance tends to infinity. -/
lemma bound_tendsto_zero {I : ℕ → ℝ} (hI : Tendsto I atTop atTop) {rr A : ℝ} (hrr : 0 < rr)
    (hA : 0 < A) (M : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (8 * M / (A * Real.sqrt (2 * π) *
      Real.sqrt ((1 / (2 * rr)) * I n)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 / (2 * rr)) * I n) atTop atTop :=
    hI.const_mul_atTop (by positivity)
  have h2 : Tendsto (fun n : ℕ => Real.sqrt ((1 / (2 * rr)) * I n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  have h3 : Tendsto (fun n : ℕ => A * Real.sqrt (2 * π) * Real.sqrt ((1 / (2 * rr)) * I n))
      atTop atTop := h2.const_mul_atTop (by positivity)
  have h4 := (tendsto_const_nhds (x := 8 * M)).div_atTop h3
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp h4


/-- **The frozen statement (steps 4–6 for one past).** For a past in the good set
(admissibility, realness at a real index, the conclusion of `Lemma_6_2` at every index), the
probability that `∫_{s₀}^{s₁} |mean_n + new part_n| ≤ M` for every `n` is zero. -/
lemma frozen_zero (hm : MollifiedL2Rep) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [hμ : IsProbabilityMeasure μ] {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ) (hr : ∀ j : Fin m, 0 < r j)
    (hqs : ∀ j : Fin m, StrictMono (qs j))
    {l s₀ s₁ rr M : ℝ} (hl : 0 < l) (hls : l < s₀) (hs : s₀ < s₁) (hsr : s₁ < rr)
    (a : Fin m → ℂ → ℂ) (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r)
    (hc0 : c ≠ 0)
    (ha : ∀ (j : Fin m) (θ : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a j z)))
    (hconj : ∀ j : Fin m, isReal j → ∀ z : ℂ, 0 < z.re →
      a j ((starRingEnd ℂ) z) = (starRingEnd ℂ) (a j z))
    (hnot : ∀ j : Fin m, ∀ P : Polynomial ℂ, P ≠ 0 → ∀ δ : ℝ, 0 < δ →
      ¬ HasL2RepOn (fun z : ℂ => P.eval z *
        (z ^ ((((qs j ⟨0, hr j⟩ : ℝ) - κ j / 2) : ℝ) : ℂ) * Complex.exp (a j z))) (-δ) δ)
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) (hψ0 : ∀ v : ℝ, 0 ≤ ψ v) (hψ1 : (∫ v : ℝ, ψ v) = 1)
    (Q : Fin m → ℂ → Ω → ℂ) (hQm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q j p.2 p.1))
    (hQv : ∀ (j : Fin m) (z : ℂ), 0 < z.re →
      Q j z =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ioo l rr) z))
    (mean : ℕ → ℝ → ℝ) (hmean : ∀ n : ℕ, Measurable (mean n))
    (hBm : ∀ n : ℕ, Measurable (fun p : Ω × ℝ =>
      futP r (dirExp qs κ) a c (fun (j : Fin m) (z : ℂ) => Q j z p.1) ψ n p.2)) :
    μ {x : Ω | ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁, (‖mean n t +
        futP r (dirExp qs κ) a c (fun (j : Fin m) (z : ℂ) => Q j z x) ψ n t‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal M} = 0 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, c j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc0 (funext hall)
  set δ : ℝ := min (s₀ - l) (rr - s₁) / 2 with hδ_def
  have hmin : 0 < min (s₀ - l) (rr - s₁) := lt_min (by linarith) (by linarith)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ (s₀ - l) / 2 := by
    rw [hδ_def]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ2 : δ ≤ (rr - s₁) / 2 := by
    rw [hδ_def]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set G : ℂ → ℂ := gIdx (dirExp qs κ j₀) (a j₀) (c j₀) with hG_def
  have hG : LaplaceAdmissible G :=
    admissible_gIdx _ _ _ fun l : Fin (r j₀) => ha j₀ _
  have hnotG : ¬ HasL2RepOn G (-δ) δ := by
    rintro ⟨(K : ℝ), hK⟩
    apply hnot j₀ (idxPoly (hr j₀) (c j₀) (qs j₀))
      (idxPoly_ne_zero (hr j₀) (c j₀) (qs j₀) (hqs j₀) hj₀) δ hδ
    refine ⟨K, fun (φ : ℝ → ℝ) (hφ : IsTest φ) (hsupp : tsupport φ ⊆ Ioo (-δ) δ) => ?_⟩
    have e : lapPair G 1 φ = lapPair (fun z : ℂ => (idxPoly (hr j₀) (c j₀) (qs j₀)).eval z *
        (z ^ ((((qs j₀ ⟨0, hr j₀⟩ : ℝ) - κ j₀ / 2) : ℝ) : ℂ) * Complex.exp (a j₀ z))) 1 φ :=
      lapPair_idxPoly (hr j₀) (c j₀) (qs j₀) (hqs j₀) (κ j₀)
        (fun z : ℂ => Complex.exp (a j₀ z)) φ
    rw [← e]
    exact hK φ hφ hsupp
  have hI := mollified_tendsto hm G hG hψ hψ0 hψ1 hδ hnotG
  have hlim := bound_tendsto_zero hI (rr := rr) (A := s₁ - s₀) (by linarith) (by linarith) M
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [hI.eventually_gt_atTop 0] with (n : ℕ)
    (hn : 0 < ∫ v in (-δ)..δ, ‖lapPair G 1 (moll ψ n v)‖ ^ (2 : ℕ))
  have hrr : 0 < rr := by linarith
  have hX : 0 ≤ (1 / (2 * rr)) * ∫ v in (-δ)..δ, ‖lapPair G 1 (moll ψ n v)‖ ^ (2 : ℕ) := by
    positivity
  have hσ : 0 < Real.sqrt ((1 / (2 * rr)) *
      ∫ v in (-δ)..δ, ‖lapPair G 1 (moll ψ n v)‖ ^ (2 : ℕ)) :=
    Real.sqrt_pos.2 (by positivity)
  calc μ {x : Ω | ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁, (‖mean n t +
        futP r (dirExp qs κ) a c (fun (j : Fin m) (z : ℂ) => Q j z x) ψ n t‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal M}
      ≤ μ {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean n t +
        futP r (dirExp qs κ) a c (fun (j : Fin m) (z : ℂ) => Q j z x) ψ n t‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal M} :=
        measure_mono fun (x : Ω) (hx : ∀ n : ℕ, _) => hx n
    _ ≤ _ := frozen_smallBall hW isReal r (dirExp qs κ) a c hc j₀
        (fun (j : Fin m) (l : Fin (r j)) => ha j _) hconj hψ n hl hδ (by linarith)
        (by linarith) hs Q hQm hQv (mean n) (hmean n) (hBm n) hσ
        (Real.sq_sqrt hX).le


/-! ## Measurability of the decomposition -/

lemma measurable_lineZ_cpow (s : ℝ) : Measurable (fun τ : ℝ => lineZ τ ^ (s : ℂ)) :=
  measurable_lineZ.pow_const _

/-- Composition form of `measurable_lam` (stated so that `lam` is not unfolded by the
unifier). -/
lemma measurable_lam_comp {γ : Type*} [MeasurableSpace γ] {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (n : ℕ) {f g : γ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun w : γ => lam ψ n (f w) (g w)) :=
  (measurable_lam hψ n).comp (f := fun w : γ => (f w, g w)) (hf.prodMk hg)

/-- The new-noise part is jointly measurable in (past, future, time). -/
lemma measurable_futP_joint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ)
    (a : Fin m → ℂ → α → ℂ) (ha : ∀ j : Fin m, Measurable (fun p : α × ℂ => a j p.2 p.1))
    (c : α → ((j : Fin m) → Fin (r j) → ℂ)) (hc : Measurable c)
    (q : Fin m → ℂ → β → ℂ) (hq : ∀ j : Fin m, Measurable (fun p : β × ℂ => q j p.2 p.1)) :
    Measurable (fun p : (α × β) × ℝ => futP r θ (fun (j : Fin m) (z : ℂ) => a j z p.1.1)
      (c p.1.1) (fun (j : Fin m) (z : ℂ) => q j z p.1.2) ψ n p.2) := by
  unfold futP
  refine Finset.measurable_sum _ fun (j : Fin m) _ => ?_
  refine Complex.measurable_re.comp (measurable_integral_param _ ?_)
  have hcj : ∀ l : Fin (r j), Measurable (fun w : ((α × β) × ℝ) × ℝ => c w.1.1.1 j l) :=
    fun l : Fin (r j) =>
      (measurable_pi_apply l).comp ((measurable_pi_apply j).comp (hc.comp measurable_fst.fst.fst))
  have hA : Measurable (fun w : ((α × β) × ℝ) × ℝ => a j (lineZ w.2) w.1.1.1) :=
    (ha j).comp (measurable_fst.fst.fst.prodMk (measurable_lineZ.comp measurable_snd))
  have hQ : Measurable (fun w : ((α × β) × ℝ) × ℝ => q j (lineZ w.2) w.1.1.2) :=
    (hq j).comp (measurable_fst.fst.snd.prodMk (measurable_lineZ.comp measurable_snd))
  have hl : Measurable (fun w : ((α × β) × ℝ) × ℝ => lam ψ n w.1.2 w.2) :=
    measurable_lam_comp hψ n measurable_fst.snd measurable_snd
  have hp : ∀ l : Fin (r j), Measurable (fun w : ((α × β) × ℝ) × ℝ =>
      lineZ w.2 ^ ((θ j l : ℝ) : ℂ)) :=
    fun l : Fin (r j) => (measurable_lineZ_cpow _).comp measurable_snd
  simp only [kerC, gIdx]
  exact ((measurable_const.mul (Finset.measurable_sum _ fun (l : Fin (r j)) _ =>
    (hcj l).mul ((hp l).mul hA.cexp))).mul hl).mul hQ

/-- The past part is jointly measurable in (past, time). -/
lemma measurable_dirPair_joint {α : Type*} [MeasurableSpace α] {m : ℕ}
    (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℕ)
    (a q : Fin m → ℂ → α → ℂ) (ha : ∀ j : Fin m, Measurable (fun p : α × ℂ => a j p.2 p.1))
    (hq : ∀ j : Fin m, Measurable (fun p : α × ℂ => q j p.2 p.1))
    (c : α → ((j : Fin m) → Fin (r j) → ℂ)) (hc : Measurable c) :
    Measurable (fun p : α × ℝ => dirPair r θ
      (fun (j : Fin m) (z : ℂ) => Complex.exp (a j z p.1) * (1 + q j z p.1)) (c p.1)
      (moll ψ n p.2)) := by
  unfold dirPair
  refine Finset.measurable_sum _ fun (j : Fin m) _ => Finset.measurable_sum _
    fun (l : Fin (r j)) _ => ?_
  refine Complex.measurable_re.comp (Measurable.mul ?_ ?_)
  · exact (measurable_pi_apply l).comp ((measurable_pi_apply j).comp (hc.comp measurable_fst))
  · unfold lapPair
    refine measurable_const.mul (measurable_integral_param _ ?_)
    have hA : Measurable (fun w : (α × ℝ) × ℝ => a j (lineZ w.2) w.1.1) :=
      (ha j).comp (measurable_fst.fst.prodMk (measurable_lineZ.comp measurable_snd))
    have hQ : Measurable (fun w : (α × ℝ) × ℝ => q j (lineZ w.2) w.1.1) :=
      (hq j).comp (measurable_fst.fst.prodMk (measurable_lineZ.comp measurable_snd))
    have hl : Measurable (fun w : (α × ℝ) × ℝ => lam ψ n w.1.2 w.2) :=
      measurable_lam_comp hψ n measurable_fst.snd measurable_snd
    have hp : Measurable (fun w : (α × ℝ) × ℝ => lineZ w.2 ^ ((θ j l : ℝ) : ℂ)) :=
      (measurable_lineZ_cpow _).comp measurable_snd
    exact (hp.mul (hA.cexp.mul (measurable_const.add hQ))).mul hl

/-- The event of the freezing set is measurable. -/
lemma measurableSet_forall_lintegral {γ : Type*} [MeasurableSpace γ] (G : ℕ → γ × ℝ → ℝ)
    (hG : ∀ n : ℕ, Measurable (G n)) (s₀ s₁ M : ℝ) :
    MeasurableSet {p : γ | ∀ n : ℕ,
      ∫⁻ t in Icc s₀ s₁, (‖G n (p, t)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M} := by
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun n : ℕ => measurableSet_le ?_ measurable_const
  exact ((hG n).nnNorm.coe_nnreal_ennreal).lintegral_prod_right'

/-! ## The diagonal decomposition (step 2) -/

/-- **Step 2, on the diagonal.** If `A = a` and `Q = q + qq` on `Re z > 0`, and the truncated
functions are admissible, then `(Y * ψ_n)(t)` is the past part (the pairing with `e^{a}(1 + q)`)
plus the new-noise part `futP`. -/
lemma diag_split {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (A Q a q qq : Fin m → ℂ → ℂ) (c : (j : Fin m) → Fin (r j) → ℂ)
    (hA : ∀ (j : Fin m) (z : ℂ), 0 < z.re → A j z = a j z)
    (hQ : ∀ (j : Fin m) (z : ℂ), 0 < z.re → Q j z = q j z + qq j z)
    (h1 : ∀ (j : Fin m) (s : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (a j z)))
    (h2 : ∀ (j : Fin m) (s : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (a j z) * q j z))
    (h3 : ∀ (j : Fin m) (s : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (a j z) * qq j z))
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) (n : ℕ) (t : ℝ) :
    dirPair r θ (fun (j : Fin m) (z : ℂ) => Complex.exp (A j z) * (1 + Q j z)) c (moll ψ n t) =
      dirPair r θ (fun (j : Fin m) (z : ℂ) => Complex.exp (a j z) * (1 + q j z)) c (moll ψ n t) +
        futP r θ a c qq ψ n t := by
  unfold dirPair futP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun (j : Fin m) _ => ?_
  have hφ := isTest_moll hψ n t
  have hsplit : ∀ l : Fin (r j),
      lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * (Complex.exp (A j z) * (1 + Q j z))) 1
          (moll ψ n t) =
        lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * (Complex.exp (a j z) * (1 + q j z))) 1
          (moll ψ n t) +
        lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (a j z) * qq j z) 1 (moll ψ n t) := by
    intro (l : Fin (r j))
    have hadm : LaplaceAdmissible
        (fun z : ℂ => z ^ (θ j l : ℂ) * (Complex.exp (a j z) * (1 + q j z))) := by
      have e : (fun z : ℂ => z ^ (θ j l : ℂ) * (Complex.exp (a j z) * (1 + q j z))) =
          fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (a j z) +
            z ^ (θ j l : ℂ) * Complex.exp (a j z) * q j z := by
        funext (z : ℂ)
        ring
      rw [e]
      exact Split.admissible_add (h1 j _) (h2 j _)
    rw [← Split.lapPair_add hadm (h3 j _) hφ]
    refine Split.lapPair_congr_line 1 _ fun τ : ℝ => ?_
    have hre : 0 < (((1 : ℝ) : ℂ) + (τ : ℂ) * I).re := by simp
    rw [hA j _ hre, hQ j _ hre]
    ring
  simp_rw [hsplit, mul_add, Complex.add_re, Finset.sum_add_distrib]
  congr 1
  rw [← Complex.re_sum]
  congr 1
  have hint : ∀ l : Fin (r j), Integrable (fun τ : ℝ => c j l * ((1 / (2 * π) : ℂ) *
      ((lineZ τ ^ (θ j l : ℂ) * Complex.exp (a j (lineZ τ)) * qq j (lineZ τ)) *
        testLaplace (moll ψ n t) (lineZ τ)))) volume := fun l : Fin (r j) =>
    ((lapPairIntegrable _ (h3 j _) _ hφ 1 one_pos).const_mul _).const_mul _
  have e2 : ∀ l : Fin (r j),
      c j l * lapPair (fun z : ℂ => z ^ (θ j l : ℂ) * Complex.exp (a j z) * qq j z) 1
        (moll ψ n t) =
      ∫ τ : ℝ, c j l * ((1 / (2 * π) : ℂ) *
        ((lineZ τ ^ (θ j l : ℂ) * Complex.exp (a j (lineZ τ)) * qq j (lineZ τ)) *
          testLaplace (moll ψ n t) (lineZ τ))) := by
    intro (l : Fin (r j))
    unfold lapPair
    rw [integral_const_mul, integral_const_mul]
    rfl
  simp_rw [e2]
  rw [← integral_finsetSum _ fun (l : Fin (r j)) _ => hint l]
  refine integral_congr_ae (Eventually.of_forall fun τ : ℝ => ?_)
  simp only [kerC, gIdx, lam, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (l : Fin (r j)) _ => ?_
  ring

/-! ## Kernels -/

lemma indicator_qKernelOn {S T : Set ℝ} (h : S ⊆ T) (z : ℂ) :
    S.indicator (qKernelOn T z) = qKernelOn S z := by
  unfold qKernelOn
  rw [indicator_indicator, inter_eq_left.2 h]

lemma qKernelOn_split {b l rr : ℝ} (hbl : b ≤ l) (hlr : l < rr) (z : ℂ) :
    (fun u : ℝ => qKernelOn (Ioo b rr) z u - qKernelOn (Ioc b l) z u) = qKernelOn (Ioo l rr) z := by
  funext (u : ℝ)
  simp only [qKernelOn, Set.indicator_apply, mem_Ioo, mem_Ioc]
  by_cases h1 : b < u <;> by_cases h2 : u ≤ l <;> by_cases h3 : u < rr <;> by_cases h4 : l < u <;>
    simp_all <;> linarith

lemma noiseKernelOn_conj (S : Set ℝ) (z : ℂ) (u : ℝ) :
    noiseKernelOn S ((starRingEnd ℂ) z) u = (starRingEnd ℂ) (noiseKernelOn S z u) := by
  by_cases hu : u ∈ S
  · simp only [noiseKernelOn, indicator_of_mem hu, noiseKernel, map_div₀, map_sub,
      ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]
  · simp [noiseKernelOn, indicator_of_notMem hu]


/-! ## Freezing under the uncompleted filtration -/

lemma lintegral_map_id_le {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (m₁ : MeasurableSpace Ω) (hm : m₁ ≤ mΩ) (f g : Ω → ℝ≥0∞) (hf : Measurable[m₁] f)
    (hfg : f ≤ᵐ[μ] g) :
    ∫⁻ y : Ω, f y ∂(@Measure.map Ω Ω mΩ m₁ id μ) ≤ ∫⁻ x : Ω, g x ∂μ := by
  have hid : @Measurable Ω Ω mΩ m₁ id := fun (s : Set Ω) (hs : MeasurableSet[m₁] s) => hm s hs
  rw [@lintegral_map Ω Ω mΩ m₁ μ f id hf hid]
  exact lintegral_mono_ae hfg

lemma lintegral_map_id_eq_zero {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (m₁ : MeasurableSpace Ω) (hm : m₁ ≤ mΩ) (f : Ω → ℝ≥0∞) (hf : Measurable[m₁] f)
    (h0 : ∀ᵐ x ∂μ, f x = 0) :
    ∫⁻ y : Ω, f y ∂(@Measure.map Ω Ω mΩ m₁ id μ) = 0 := by
  refine le_antisymm ?_ bot_le
  have := @lintegral_map_id_le Ω mΩ μ m₁ hm f (fun _ : Ω => (0 : ℝ≥0∞)) hf
    (h0.mono fun (x : Ω) (hx : f x = 0) => le_of_eq hx)
  simpa using this

end

end Lemma63

open Lemma63 in
/-- **Round 4b, block F. Lemma 6.3**, assuming `Lemma_6_2` and `MollifiedL2Rep` (block E): given
a direction `P` measurable for the noise up to `l` and never zero, almost surely the integrals
`∫_{s₀}^{s₁} |(Y_P * ψ_n)(t)| dt` are not bounded by `M` for all `n`. -/
theorem lemma_6_3 (h62 : Lemma_6_2) (hm : MollifiedL2Rep) : Lemma_6_3 := by
  intro (Ω : Type) mΩ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (r : Fin m → ℕ) (qs : (j : Fin m) → Fin (r j) → ℤ) (κ : Fin m → ℝ)
    hr hqs hθ0 (b : ℝ) (l : ℝ) (s₀ : ℝ) (s₁ : ℝ) (rr : ℝ) hb hbl hls hs hsr
    (A : Fin m → ℂ → Ω → ℂ) (Q : Fin m → ℂ → Ω → ℂ) hAm hQm hAd hQd hAv hQv
    (ψ : ℝ → ℝ) hψ hψ0 hψ1 (P : Ω → ((j : Fin m) → Fin (r j) → ℂ)) hPm hPc hP0 (M : ℝ)
  have : IsProbabilityMeasure μ := hμ
  have hl0 : 0 < l := hb.trans_le hbl
  have hlr : l < rr := by linarith
  have hψc : Continuous ψ := hψ.1.continuous
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmPΩ : noiseSigma W (Ioc 0 l) ≤ mΩ := NoiseRestrict.noiseSigma_le hW _
  have hmFΩ : noiseSigma W (Ioo l rr) ≤ mΩ := NoiseRestrict.noiseSigma_le hW _
  obtain ⟨hNKm, hNKd, hNKg⟩ := noiseKernelDominated
  obtain ⟨hQKm, hQKd, hQKg⟩ := qKernelDominated b hb
  /- Step 1: versions measurable for the noise on `(0, b)`, `(b, l]` and `(l, rr)`. -/
  have hAex : ∀ j : Fin m, ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod (noiseSigma W (Ioo 0 b)) (borel ℂ)]
        (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z) :=
    fun j : Fin m => noiseGVersionOn Ω μ hμ m W hW isReal j noiseKernel (Ioo 0 b)
      measurableSet_Ioo (fun (z : ℂ) _ => hNKm z) (fun (u : ℝ) _ => (hNKd u).differentiableOn)
      hNKg
  choose A' hA'm hA'd hA'v using hAex
  have hQex : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioi b → ∀ j : Fin m, ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod (noiseSigma W S) (borel ℂ)]
        (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal W j (qKernelOn S z) := by
    intro (S : Set ℝ) (hS : MeasurableSet S) (hSb : S ⊆ Ioi b) (j : Fin m)
    obtain ⟨(G : ℂ → Ω → ℂ), h1, h2, h3⟩ := noiseGVersionOn Ω μ hμ m W hW isReal j (qKernelOn (Ioi b)) S hS
      (fun (z : ℂ) _ => hQKm z) (fun (u : ℝ) (hu : 0 < u) => (hQKd u hu).differentiableOn) hQKg
    refine ⟨G, h1, h2, fun (z : ℂ) (hz : 0 < z.re) => ?_⟩
    rw [← indicator_qKernelOn hSb z]
    exact h3 z hz
  choose Q' hQ'm hQ'd hQ'v using hQex (Ioc b l) measurableSet_Ioc
    (fun (u : ℝ) (hu : u ∈ Ioc b l) => hu.1)
  choose Q'' hQ''m hQ''d hQ''v using hQex (Ioo l rr) measurableSet_Ioo
    (fun (u : ℝ) (hu : u ∈ Ioo l rr) => show b < u from hbl.trans_lt hu.1)
  have hA'P : ∀ j : Fin m, Measurable[MeasurableSpace.prod (noiseSigma W (Ioc 0 l)) (borel ℂ)]
      (fun p : Ω × ℂ => A' j p.2 p.1) := fun j : Fin m =>
    (hA'm j).mono (MeasurableSpace.prod_mono (NoiseRestrict.noiseSigma_mono W
      fun (u : ℝ) (hu : u ∈ Ioo 0 b) => ⟨hu.1, hu.2.le.trans hbl⟩) le_rfl) le_rfl
  have hQ'P : ∀ j : Fin m, Measurable[MeasurableSpace.prod (noiseSigma W (Ioc 0 l)) (borel ℂ)]
      (fun p : Ω × ℂ => Q' j p.2 p.1) := fun j : Fin m =>
    (hQ'm j).mono (MeasurableSpace.prod_mono (NoiseRestrict.noiseSigma_mono W
      fun (u : ℝ) (hu : u ∈ Ioc b l) => ⟨hb.trans hu.1, hu.2⟩) le_rfl) le_rfl
  have hA'Ω : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => A' j p.2 p.1) := fun j : Fin m =>
    (hA'P j).mono (MeasurableSpace.prod_mono hmPΩ le_rfl) le_rfl
  have hQ'Ω : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q' j p.2 p.1) := fun j : Fin m =>
    (hQ'P j).mono (MeasurableSpace.prod_mono hmPΩ le_rfl) le_rfl
  have hQ''Ω : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => Q'' j p.2 p.1) := fun j : Fin m =>
    (hQ''m j).mono (MeasurableSpace.prod_mono hmFΩ le_rfl) le_rfl
  /- Almost sure facts on the diagonal: `A = A'`, `Q = Q' + Q''` (`versionUnique`,
  `VersionAdditive` in the form `noiseGval_sub`), and admissibility (`truncatedAdmissible`). -/
  have hD1 : ∀ᵐ x ∂μ, ∀ (j : Fin m) (z : ℂ), 0 < z.re → A j z x = A' j z x := by
    rw [ae_all_iff]
    intro (j : Fin m)
    have h := versionUnique Ω μ {z : ℂ | 0 < z.re} hU (A j) (A' j)
      ((hAd j).mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => A j z x) _) =>
        hx.continuousOn)
      ((hA'd j).mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => A' j z x) _) =>
        hx.continuousOn)
      (fun (z : ℂ) (hz : 0 < z.re) => (hAv j z hz).trans (hA'v j z hz).symm)
    filter_upwards [h] with (x : Ω) hx (z : ℂ) (hz : 0 < z.re) using hx z hz
  have hD2 : ∀ᵐ x ∂μ, ∀ (j : Fin m) (z : ℂ), 0 < z.re → Q j z x = Q' j z x + Q'' j z x := by
    rw [ae_all_iff]
    intro (j : Fin m)
    have hpt : ∀ z ∈ {z : ℂ | 0 < z.re},
        Q j z =ᵐ[μ] (fun (w : ℂ) (x : Ω) => Q' j w x + Q'' j w x) z := by
      intro (z : ℂ) (hz : 0 < z.re)
      have hk1 := Split.memLp_qKernelOn (Ioo b rr) measurableSet_Ioo b hb
        (fun (u : ℝ) (hu : u ∈ Ioo b rr) => le_of_lt hu.1) z hz
      have hk2 := Split.memLp_qKernelOn (Ioc b l) measurableSet_Ioc b hb
        (fun (u : ℝ) (hu : u ∈ Ioc b l) => le_of_lt hu.1) z hz
      have hsub := Split.noiseGval_sub hW isReal j hk1 hk2
      rw [qKernelOn_split hbl hlr z] at hsub
      filter_upwards [hQv j z hz, hQ'v j z hz, hQ''v j z hz, hsub] with (x : Ω) e1 e2 e3 e4
      show Q j z x = Q' j z x + Q'' j z x
      rw [e1, e2, e3, e4]
      ring
    have hc2 : ∀ᵐ x ∂μ, ContinuousOn (fun z : ℂ => Q' j z x + Q'' j z x) {z : ℂ | 0 < z.re} := by
      filter_upwards [hQ'd j, hQ''d j] with (x : Ω) h1 h2
      exact (h1.add h2).continuousOn
    have h := versionUnique Ω μ {z : ℂ | 0 < z.re} hU (Q j)
      (fun (w : ℂ) (x : Ω) => Q' j w x + Q'' j w x)
      ((hQd j).mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => Q j z x) _) =>
        hx.continuousOn) hc2 hpt
    filter_upwards [h] with (x : Ω) hx (z : ℂ) (hz : 0 < z.re) using hx z hz
  have hT1 : ∀ᵐ x ∂μ, ∀ (j : Fin m) (s : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (A' j z x)) ∧
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (A' j z x) * Q' j z x) := by
    rw [ae_all_iff]
    intro (j : Fin m)
    exact truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioc b l) hb measurableSet_Ioc
      (fun (u : ℝ) (hu : u ∈ Ioc b l) => hu.1) (A' j) (Q' j) (hA'Ω j) (hQ'Ω j) (hA'd j)
      (hQ'd j) (hA'v j) (hQ'v j)
  have hT2 : ∀ᵐ x ∂μ, ∀ (j : Fin m) (s : ℝ),
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (A' j z x)) ∧
      LaplaceAdmissible (fun z : ℂ => z ^ (s : ℂ) * Complex.exp (A' j z x) * Q'' j z x) := by
    rw [ae_all_iff]
    intro (j : Fin m)
    exact truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioo l rr) hb measurableSet_Ioo
      (fun (u : ℝ) (hu : u ∈ Ioo l rr) => show b < u from hbl.trans_lt hu.1) (A' j) (Q'' j)
      (hA'Ω j) (hQ''Ω j) (hA'd j) (hQ''d j) (hA'v j) (hQ''v j)
  /- Almost sure facts about the past: realness at a real index (`realIndexConj`) and the
  conclusion of `Lemma_6_2`. -/
  have hG2 : ∀ᵐ x ∂μ, ∀ j : Fin m, isReal j → ∀ z : ℂ, 0 < z.re →
      A' j ((starRingEnd ℂ) z) x = (starRingEnd ℂ) (A' j z x) := by
    rw [ae_all_iff]
    intro (j : Fin m)
    by_cases hj : isReal j
    · have h := realIndexConj Ω μ hμ m W hW isReal j hj (noiseKernelOn (Ioo 0 b))
        (fun (z : ℂ) (hz : 0 < z.re) =>
          (noiseKernelBound.1 z hz).indicator measurableSet_Ioo.nullMeasurableSet)
        (fun (z : ℂ) _ (u : ℝ) => noiseKernelOn_conj (Ioo 0 b) z u) (A' j)
        ((hA'd j).mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => A' j z x) _) =>
          hx.continuousOn) (hA'v j)
      filter_upwards [h] with (x : Ω) hx _ using hx
    · exact Eventually.of_forall fun (x : Ω) (h : isReal j) => absurd h hj
  have hG3 : ∀ᵐ x ∂μ, ∀ j : Fin m, ∀ Pl : Polynomial ℂ, Pl ≠ 0 → ∀ δ : ℝ, 0 < δ →
      ¬ HasL2RepOn (fun z : ℂ => Pl.eval z *
        (z ^ ((((qs j ⟨0, hr j⟩ : ℝ) - κ j / 2) : ℝ) : ℂ) * Complex.exp (A' j z x))) (-δ) δ := by
    rw [ae_all_iff]
    intro (j : Fin m)
    exact h62 Ω μ hμ m W hW isReal j b _ hb (hθ0 j) (A' j) (hA'Ω j) (hA'd j) (hA'v j)
  /- Step 2: the freezing set, "past part + new-noise part" with the past and the future
  noise in separate coordinates. -/
  set S : Set (Ω × Ω) := {p : Ω × Ω | ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁,
    (‖dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (A' j z p.1) * (1 + Q' j z p.1)) (P p.1) (moll ψ n t) +
      futP r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => A' j z p.1) (P p.1)
        (fun (j : Fin m) (z : ℂ) => Q'' j z p.2) ψ n t‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M}
    with hS_def
  have hmean : ∀ n : ℕ, Measurable[MeasurableSpace.prod (noiseSigma W (Ioc 0 l)) (borel ℝ)]
      (fun p : Ω × ℝ => dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (A' j z p.1) * (1 + Q' j z p.1)) (P p.1) (moll ψ n p.2)) :=
    fun n : ℕ => @measurable_dirPair_joint Ω (noiseSigma W (Ioc 0 l)) m r (dirExp qs κ) ψ hψc n
      A' Q' hA'P hQ'P P hPm
  have hfut : ∀ n : ℕ, Measurable[MeasurableSpace.prod (MeasurableSpace.prod
      (noiseSigma W (Ioc 0 l)) (noiseSigma W (Ioo l rr))) (borel ℝ)]
      (fun p : (Ω × Ω) × ℝ => futP r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => A' j z p.1.1)
        (P p.1.1) (fun (j : Fin m) (z : ℂ) => Q'' j z p.1.2) ψ n p.2) :=
    fun n : ℕ => @measurable_futP_joint Ω Ω (noiseSigma W (Ioc 0 l)) (noiseSigma W (Ioo l rr)) m r
      (dirExp qs κ) ψ hψc n A' hA'P P hPm Q'' hQ''m
  have hfst : @Measurable ((Ω × Ω) × ℝ) (Ω × ℝ)
      (MeasurableSpace.prod (MeasurableSpace.prod (noiseSigma W (Ioc 0 l))
        (noiseSigma W (Ioo l rr))) (borel ℝ))
      (MeasurableSpace.prod (noiseSigma W (Ioc 0 l)) (borel ℝ))
      (fun q : (Ω × Ω) × ℝ => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hSm : MeasurableSet[MeasurableSpace.prod (noiseSigma W (Ioc 0 l))
      (noiseSigma W (Ioo l rr))] S := by
    have h := @measurableSet_forall_lintegral (Ω × Ω)
      (MeasurableSpace.prod (noiseSigma W (Ioc 0 l)) (noiseSigma W (Ioo l rr)))
      (fun (n : ℕ) (q : (Ω × Ω) × ℝ) =>
        (fun p : Ω × ℝ => dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
          Complex.exp (A' j z p.1) * (1 + Q' j z p.1)) (P p.1) (moll ψ n p.2)) (q.1.1, q.2) +
        (fun p : (Ω × Ω) × ℝ => futP r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => A' j z p.1.1)
          (P p.1.1) (fun (j : Fin m) (z : ℂ) => Q'' j z p.1.2) ψ n p.2) q)
      (fun n : ℕ => ((hmean n).comp (f := fun q : (Ω × Ω) × ℝ => (q.1.1, q.2)) hfst).add
        (hfut n)) s₀ s₁ M
    exact h
  /- Step 4: freezing. The frozen probability vanishes for almost every past. -/
  have hYm : @Measurable Ω Ω mΩ (noiseSigma W (Ioc 0 l)) id :=
    fun (s : Set Ω) (hs : MeasurableSet[noiseSigma W (Ioc 0 l)] s) => hmPΩ s hs
  have hZm : @Measurable Ω Ω mΩ (noiseSigma W (Ioo l rr)) id :=
    fun (s : Set Ω) (hs : MeasurableSet[noiseSigma W (Ioo l rr)] s) => hmFΩ s hs
  have hdisj : Disjoint (Ioc 0 l) (Ioo l rr) :=
    Set.disjoint_left.2 fun (u : ℝ) (h1 : u ∈ Ioc 0 l) (h2 : u ∈ Ioo l rr) =>
      absurd h2.1 (not_lt.2 h1.2)
  have hind : @IndepFun Ω Ω Ω mΩ (noiseSigma W (Ioc 0 l)) (noiseSigma W (Ioo l rr)) id id μ := by
    refine (IndepFun_iff_Indep (mβ := noiseSigma W (Ioc 0 l)) (mγ := noiseSigma W (Ioo l rr))
      id id μ).2 ?_
    rw [MeasurableSpace.comap_id, MeasurableSpace.comap_id]
    exact NoiseRestrict.indep_of_disjoint hW hdisj
  have hfreeze := @freezing Ω mΩ μ hμ Ω Ω (noiseSigma W (Ioc 0 l)) (noiseSigma W (Ioo l rr)) id id
    hYm hZm hind S hSm
  have hf_meas : Measurable[noiseSigma W (Ioc 0 l)]
      (fun y : Ω => μ {x : Ω | (y, id x) ∈ S}) := by
    have : IsFiniteMeasure (μ.trim hmFΩ) := isFiniteMeasure_trim hmFΩ
    have h := @measurable_measure_prodMk_left Ω Ω (noiseSigma W (Ioc 0 l))
      (noiseSigma W (Ioo l rr)) (μ.trim hmFΩ) _ S hSm
    have e : (fun y : Ω => μ {x : Ω | (y, id x) ∈ S}) =
        fun y : Ω => (μ.trim hmFΩ) (Prod.mk y ⁻¹' S) := by
      funext (y : Ω)
      rw [trim_measurableSet_eq hmFΩ
        (@measurable_prodMk_left Ω Ω (noiseSigma W (Ioc 0 l)) (noiseSigma W (Ioo l rr)) y S hSm)]
      rfl
    rw [e]
    exact h
  have hf_zero : ∀ᵐ y ∂μ, μ {x : Ω | (y, id x) ∈ S} = 0 := by
    filter_upwards [hT2, hG2, hG3] with (y : Ω) hy2 hy3 hy4
    have hmean_y : ∀ n : ℕ, Measurable (fun t : ℝ => dirPair r (dirExp qs κ)
        (fun (j : Fin m) (z : ℂ) => Complex.exp (A' j z y) * (1 + Q' j z y)) (P y)
          (moll ψ n t)) := by
      intro (n : ℕ)
      have hy : @Measurable ℝ (Ω × ℝ) (borel ℝ)
          (MeasurableSpace.prod (noiseSigma W (Ioc 0 l)) (borel ℝ))
          (fun t : ℝ => (y, t)) := measurable_const.prodMk measurable_id
      exact (hmean n).comp (f := fun t : ℝ => (y, t)) hy
    have hBm_y : ∀ n : ℕ, Measurable (fun p : Ω × ℝ => futP r (dirExp qs κ)
        (fun (j : Fin m) (z : ℂ) => A' j z y) (P y)
          (fun (j : Fin m) (z : ℂ) => Q'' j z p.1) ψ n p.2) := by
      intro (n : ℕ)
      have hy : @Measurable (Ω × ℝ) ((Ω × Ω) × ℝ) (MeasurableSpace.prod mΩ (borel ℝ))
          (MeasurableSpace.prod (MeasurableSpace.prod (noiseSigma W (Ioc 0 l))
            (noiseSigma W (Ioo l rr))) (borel ℝ))
          (fun p : Ω × ℝ => ((y, p.1), p.2)) :=
        (measurable_const.prodMk (hZm.comp measurable_fst)).prodMk measurable_snd
      exact (hfut n).comp (f := fun p : Ω × ℝ => ((y, p.1), p.2)) hy
    exact frozen_zero hm hW isReal r qs κ hr hqs hl0 hls hs hsr
      (fun (j : Fin m) (z : ℂ) => A' j z y) (P y) (hPc y) (hP0 y)
      (fun (j : Fin m) (s : ℝ) => (hy2 j s).1) hy3 hy4 hψ hψ0 hψ1 Q'' hQ''Ω hQ''v
      (fun (n : ℕ) (t : ℝ) => dirPair r (dirExp qs κ)
        (fun (j : Fin m) (z : ℂ) => Complex.exp (A' j z y) * (1 + Q' j z y)) (P y) (moll ψ n t))
      hmean_y hBm_y
  have hzero := lintegral_map_id_eq_zero μ (noiseSigma W (Ioc 0 l)) hmPΩ _ hf_meas hf_zero
  /- Step 2 on the diagonal: the event lies almost surely in `{x | (x, x) ∈ S}`. -/
  have hsub : {x : Ω | ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁,
      (‖dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (A j z x) * (1 + Q j z x)) (P x)
          (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M} ≤ᵐ[μ]
      {x : Ω | (id x, id x) ∈ S} := by
    filter_upwards [hD1, hD2, hT1, hT2] with (x : Ω) hx1 hx2 hx3 hx4
      (hx : ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁, (‖dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (A j z x) * (1 + Q j z x)) (P x)
          (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M)
    show ∀ n : ℕ, _
    intro (n : ℕ)
    have e : ∀ t : ℝ, dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (A j z x) * (1 + Q j z x)) (P x)
          (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v))) =
        dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
          Complex.exp (A' j z x) * (1 + Q' j z x)) (P x) (moll ψ n t) +
        futP r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => A' j z x) (P x)
          (fun (j : Fin m) (z : ℂ) => Q'' j z x) ψ n t := fun t : ℝ =>
      diag_split r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) => A j z x)
        (fun (j : Fin m) (z : ℂ) => Q j z x) (fun (j : Fin m) (z : ℂ) => A' j z x)
        (fun (j : Fin m) (z : ℂ) => Q' j z x) (fun (j : Fin m) (z : ℂ) => Q'' j z x) (P x)
        hx1 hx2 (fun (j : Fin m) (s : ℝ) => (hx3 j s).1) (fun (j : Fin m) (s : ℝ) => (hx3 j s).2)
        (fun (j : Fin m) (s : ℝ) => (hx4 j s).2) hψ n t
    have h := hx n
    simp only [e] at h
    exact h
  refine le_antisymm ?_ bot_le
  calc μ {x : Ω | ∀ n : ℕ, ∫⁻ t in Icc s₀ s₁,
      (‖dirPair r (dirExp qs κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (A j z x) * (1 + Q j z x)) (P x)
          (fun v : ℝ => (2 : ℝ) ^ n * ψ ((2 : ℝ) ^ n * (t - v)))‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M}
      ≤ μ {x : Ω | (id x, id x) ∈ S} := measure_mono_ae hsub
    _ = 0 := by rw [hfreeze, hzero]

end LocalSigns
