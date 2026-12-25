import LocalSigns.Interfaces3c

set_option autoImplicit false

/-!
# Round 3c of stage 3, block P1: joint convergence at the nodes, and the limit objects

Proved here (targets of `Interfaces3c.lean`, block P1):

* `limitObjectExists : LimitObjectExists`. `WhiteNoiseExists` gives the space and the `2m`
  noises; `NoiseGVersion`, with the ambient σ-algebra and the hypotheses supplied by
  `NoiseKernelDominated`, gives for each `j` an analytic version of `𝒢_j = noiseG`; `choose`
  collects them.
* `nodeCLT : NodeCLT` (the proof of Proposition 5.1, "Primes", the paper). Fix
  `γ : Fin n → ℂ`, `a = 1/T`, `Y = cutoffY X`.
  - The functional `∑_k Re(γ_k G_{j_k,X}(1 + i t_k))` is `∑_{p ≤ Y} v_p χ_D(p)` with
    `v_p = ∑_k Re(γ_k b_{j_k}(p) h_p(1 + i t_k))` at primes (`coefV`, `functional_eq`;
    `χ_D(p)` is real).
  - `CharSumCLT` applies: `Y^r ≤ X^{1/2}` (`cutoff_pow_le`);
    `|v_p| ≤ a · 2H ∑_k |γ_k| |t_k| → 0`, from `|h_p(1+it)| ≤ 2a|t|` (`norm_hcoef_le`: mean value
    inequality with `|∂_t h_p| ≤ p^{-1/2} a log p ≤ 2a`); and, by
    `Re c Re c' = (Re(c c̄') + Re(c c'))/2` (`sum_sq_re`, `sum_sq_coefV`), `∑_p v_p²` is a fixed
    combination of the two sums of `ArithCovariance`, taken at the pairs `(t_k, t_{k'})` with
    `R = |t_k| + |t_{k'}|` (hypotheses: `a → 0⁺` by `Transform.inv_T_tendsto`, `Y ≥ 1`
    eventually, `Y^{-2a}/a → 0` by `cutoff_gap`). Its limit `σ²` is
    `varForm` of the two matrices of `logCov`.
  - The same functional of the limit vector has law `N(0, σ²)`: `NoiseGLaw` with
    `κ_k = noiseKernel (1 + i t_k)` (in `L²` by `NoiseKernelBound`), whose covariance integrals
    are the same `logCov` by `NoiseCovFormula`.
  - `TendstoInDistLawCongr` moves the limit of `CharSumCLT` (the identity on
    `(ℝ, N(0, σ²))`) to the white-noise space, and the complex part of `CramerWoldVarying`
    gives the vector (each coordinate of the limit is measurable by `IsWhiteNoise.meas`; on `ℤ`
    every function is measurable).

Helper declarations are in the namespace `LocalSigns.NodeCLT`. Every bound variable of a
statement has an explicit type.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace NodeCLT

/-! ## The cutoff `Y = cutoffY X` -/

/-- `Y^r ≤ X^{1/2}` eventually, for `Y = cutoffY X`. -/
lemma cutoff_pow_le (r : ℕ) :
    ∀ᶠ X : ℝ in atTop, ((cutoffY X : ℕ) : ℝ) ^ r ≤ X ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (4 * (r : ℝ) ^ 2 + 1)))]
    with (X : ℝ) hX
  have hX1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hX
  have hX0 : 0 < X := lt_trans one_pos hX1
  have hL : Real.exp (4 * (r : ℝ) ^ 2 + 1) ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp (4 * (r : ℝ) ^ 2 + 1))]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hLpos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLL : 4 * (r : ℝ) ^ 2 + 1 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp (4 * (r : ℝ) ^ 2 + 1)]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hs : 2 * (r : ℝ) ≤ Real.sqrt (Real.log (Real.log X)) := by
    rw [show 2 * (r : ℝ) = Real.sqrt ((2 * (r : ℝ)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspos : 0 < Real.sqrt (Real.log (Real.log X)) :=
    Real.sqrt_pos.mpr (by nlinarith)
  set E : ℝ := Real.exp (Real.log X / Real.sqrt (Real.log (Real.log X))) with hE
  have hY : ((cutoffY X : ℕ) : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
  calc ((cutoffY X : ℕ) : ℝ) ^ r ≤ E ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hY r
    _ = Real.exp (r * (Real.log X / Real.sqrt (Real.log (Real.log X)))) := by
        rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log X * (1 / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', div_le_iff₀ hspos]
        nlinarith
    _ = X ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hX0]

/-- `Y ≥ 1` eventually, for `Y = cutoffY X`. -/
lemma cutoff_one_le : ∀ᶠ X : ℝ in atTop, 1 ≤ cutoffY X := by
  obtain ⟨X₁, hX₁⟩ := cutoff_asymp 0 0 0 0
  filter_upwards [eventually_ge_atTop X₁] with (X : ℝ) hX using (hX₁ X hX).2.1

/-- `Y^{-2a}/a → 0` for `Y = cutoffY X`, `a = 1/T`: from
`Transform.sqrt_cutoff_tendsto`, stated for `⌊√Y⌋`, by monotonicity. -/
lemma cutoff_gap {T : ℝ → ℝ} (hT : Admissible T) :
    Tendsto (fun X : ℝ => ((cutoffY X : ℕ) : ℝ) ^ (-(2 * (1 / T X))) / (1 / T X)) atTop
      (𝓝 0) := by
  have hs := Transform.sqrt_cutoff_tendsto hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [hT.1.eventually_gt_atTop 0] with (X : ℝ) hX
    have : 0 < 1 / T X := one_div_pos.mpr hX
    positivity
  · filter_upwards [hT.1.eventually_gt_atTop 0, cutoff_one_le] with (X : ℝ) hX hY
    have ha : 0 < 1 / T X := one_div_pos.mpr hX
    have hsq1 : 1 ≤ Nat.sqrt (cutoffY X) := Nat.le_sqrt.mpr (by simpa using hY)
    have hsqle : Nat.sqrt (cutoffY X) ≤ cutoffY X := Nat.sqrt_le_self _
    apply div_le_div_of_nonneg_right _ ha.le
    apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hsq1) (by exact_mod_cast hsqle)
    linarith

/-! ## The coefficients -/

/-- `|h_p(1+it)| ≤ 2a|t|` for `a ≥ 0` (mean value inequality, `h_p(1) = 0`,
`|∂_t h_p| ≤ p^{-1/2} a log p ≤ 2a`). -/
lemma norm_hcoef_le (a : ℝ) (ha : 0 ≤ a) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖hcoef a p (1 + (t : ℂ) * I)‖ ≤ 2 * a * |t| := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have hlog2 : Real.log p ≤ 2 * Real.sqrt p := by
    have h3 : Real.log p = 2 * Real.log (Real.sqrt p) := by
      rw [Real.log_sqrt hp'.le]; ring
    have h4 := Real.log_le_sub_one_of_pos hsq
    linarith
  have hb : ∀ s : ℝ, ‖hcoefDeriv a p s‖ ≤ 2 * a := by
    intro (s : ℝ)
    rw [NoiseCov.norm_hcoefDeriv a ha p hp s]
    have he : Real.exp (-(a * Real.log p)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg ha hlog; linarith)
    have h1 : (a * Real.log p) * Real.exp (-(a * Real.log p)) ≤ a * Real.log p := by
      calc (a * Real.log p) * Real.exp (-(a * Real.log p)) ≤ (a * Real.log p) * 1 :=
            mul_le_mul_of_nonneg_left he (mul_nonneg ha hlog)
        _ = a * Real.log p := mul_one _
    calc (Real.sqrt p)⁻¹ * ((a * Real.log p) * Real.exp (-(a * Real.log p)))
        ≤ (Real.sqrt p)⁻¹ * (a * (2 * Real.sqrt p)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsq.le)
          exact h1.trans (mul_le_mul_of_nonneg_left hlog2 ha)
      _ = 2 * a := by field_simp
  have hd : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt (fun s : ℝ => hcoef a p (1 + (s : ℂ) * I))
      (hcoefDeriv a p s) univ s :=
    fun (s : ℝ) (_ : s ∈ (univ : Set ℝ)) => (NoiseCov.hasDerivAt_hcoef a p s hp).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun (s : ℝ) (_ : s ∈ (univ : Set ℝ)) => hb s) convex_univ (mem_univ 0) (mem_univ t)
  have h0 : hcoef a p (1 + ((0 : ℝ) : ℂ) * I) = 0 := by simp [hcoef]
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- The values `noiseG` are measurable. -/
lemma measurable_noiseG {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ} (hWn : IsWhiteNoise μ (2 * m) Wn)
    (isReal : Fin m → Prop) (j : Fin m) (z : ℂ) : Measurable (noiseG isReal Wn j z) := by
  by_cases h : isReal j
  · have e : noiseG isReal Wn j z = cW Wn ⟨2 * j, by omega⟩ (noiseKernel z) :=
      funext fun (x : Ω) => ite_eq_left h
    rw [e]
    exact AnalyticVersion.measurable_cW hWn _ _
  · have e : noiseG isReal Wn j z = fun x : Ω => (cW Wn ⟨2 * j, by omega⟩ (noiseKernel z) x +
        I * cW Wn ⟨2 * j + 1, by omega⟩ (noiseKernel z) x) / (Real.sqrt 2 : ℂ) :=
      funext fun (x : Ω) => ite_eq_right h
    rw [e]
    exact ((AnalyticVersion.measurable_cW hWn _ _).add
      (measurable_const.mul (AnalyticVersion.measurable_cW hWn _ _))).div_const _

/-- `(∑_k Re c_k)² = ∑_{k,k'} (Re(c_k c̄_{k'}) + Re(c_k c_{k'}))/2`, summed over `p`. -/
lemma sum_sq_re {n : ℕ} (P : Finset ℕ) (c : Fin n → ℕ → ℂ) :
    ∑ p ∈ P, (∑ k : Fin n, (c k p).re) ^ (2 : ℕ) =
      ∑ k : Fin n, ∑ k' : Fin n, (1 / 2 : ℝ) *
        (∑ p ∈ P, (c k p * (starRingEnd ℂ) (c k' p) + c k p * c k' p)).re := by
  have h : ∀ p : ℕ, (∑ k : Fin n, (c k p).re) ^ (2 : ℕ) = ∑ k : Fin n, ∑ k' : Fin n,
      (1 / 2 : ℝ) * (c k p * (starRingEnd ℂ) (c k' p) + c k p * c k' p).re := by
    intro (p : ℕ)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun (k : Fin n) _ => Finset.sum_congr rfl fun (k' : Fin n) _ => ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_congr rfl fun (p : ℕ) _ => h p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun (k : Fin n) _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (k' : Fin n) _ => ?_
  rw [← Finset.mul_sum, Complex.re_sum]

/-- The coefficient `v_p` of the functional `∑_k Re(γ_k G_{j_k,X}(1 + i t_k))`:
`∑_k Re(γ_k b_{j_k}(p) h_p(1 + i t_k))` at primes `p ≤ Y`, and `0` elsewhere. -/
def coefV {m n : ℕ} (A : ArithData m) (js : Fin n → Fin m) (ts : Fin n → ℝ) (γ : Fin n → ℂ)
    (Y : ℕ) (a : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ p ≤ Y then
    ∑ k : Fin n, (γ k * A.b (js k) p 1 * hcoef a p (1 + (ts k : ℂ) * I)).re
  else 0

/-- The functional is a character sum: `∑_k Re(γ_k G_{j_k}(1 + i t_k)) = ∑_{p ≤ Y} v_p χ_D(p)`
(`χ_D(p)` is real). -/
lemma functional_eq {m n : ℕ} (A : ArithData m) (js : Fin n → Fin m) (ts : Fin n → ℝ)
    (γ : Fin n → ℂ) (Y : ℕ) (a : ℝ) (D : ℤ) :
    ∑ k : Fin n, (γ k * primeSumG A (js k) Y a D (1 + (ts k : ℂ) * I)).re =
      ∑ p ∈ Finset.range (Y + 1), coefV A js ts γ Y a p * (kronecker D p : ℝ) := by
  have h1 : ∀ k : Fin n, (γ k * primeSumG A (js k) Y a D (1 + (ts k : ℂ) * I)).re =
      ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
        (γ k * A.b (js k) p 1 * hcoef a p (1 + (ts k : ℂ) * I)).re * (kronecker D p : ℝ) := by
    intro (k : Fin n)
    rw [primeSumG, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun (p : ℕ) _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_intCast, Complex.re_mul_ofReal]
  rw [Finset.sum_congr rfl fun (k : Fin n) _ => h1 k, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun (p : ℕ) hp => ?_
  have hpY : p ≤ Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  by_cases hpr : p.Prime
  · rw [ite_eq_left hpr, coefV, ite_eq_left ⟨hpr, hpY⟩, Finset.sum_mul]
  · rw [ite_eq_right hpr, coefV, ite_eq_right (fun h : p.Prime ∧ p ≤ Y => hpr h.1), zero_mul]

/-- `∑_p v_p²` in terms of the two sums of `ArithCovariance`. -/
lemma sum_sq_coefV {m n : ℕ} (A : ArithData m) (js : Fin n → Fin m) (ts : Fin n → ℝ)
    (γ : Fin n → ℂ) (Y : ℕ) (a : ℝ) :
    ∑ p ∈ Finset.range (Y + 1), coefV A js ts γ Y a p ^ (2 : ℕ) =
      ∑ k : Fin n, ∑ k' : Fin n, (1 / 2 : ℝ) *
        (γ k * (starRingEnd ℂ) (γ k') *
            (∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
              A.b (js k) p 1 * (starRingEnd ℂ) (A.b (js k') p 1) *
                hcoef a p (1 + (ts k : ℂ) * I) *
                  (starRingEnd ℂ) (hcoef a p (1 + (ts k' : ℂ) * I))) +
          γ k * γ k' *
            (∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
              A.b (js k) p 1 * A.b (js k') p 1 * hcoef a p (1 + (ts k : ℂ) * I) *
                hcoef a p (1 + (ts k' : ℂ) * I))).re := by
  have h1 : ∑ p ∈ Finset.range (Y + 1), coefV A js ts γ Y a p ^ (2 : ℕ) =
      ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
        (∑ k : Fin n, (γ k * A.b (js k) p 1 * hcoef a p (1 + (ts k : ℂ) * I)).re) ^ (2 : ℕ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun (p : ℕ) hp => ?_
    have hpY : p ≤ Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpr : p.Prime
    · rw [ite_eq_left hpr, coefV, ite_eq_left ⟨hpr, hpY⟩]
    · rw [ite_eq_right hpr, coefV, ite_eq_right (fun h : p.Prime ∧ p ≤ Y => hpr h.1)]
      norm_num
  rw [h1, sum_sq_re _
    (fun (k : Fin n) (p : ℕ) => γ k * A.b (js k) p 1 * hcoef a p (1 + (ts k : ℂ) * I))]
  refine Finset.sum_congr rfl fun (k : Fin n) _ => Finset.sum_congr rfl fun (k' : Fin n) _ => ?_
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun (p : ℕ) _ => ?_
  simp only [map_mul]
  ring

/-- The variance of `NoiseGLaw`, for given covariance matrices `C₁` (of `𝒢 conj 𝒢`) and `C₂`
(of `𝒢 𝒢`). -/
def varForm {m n : ℕ} (isReal : Fin m → Prop) (js : Fin n → Fin m) (γ : Fin n → ℂ)
    (C₁ C₂ : Fin n → Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ∑ i' : Fin n, (1 / 2 : ℝ) *
    (γ i * (starRingEnd ℂ) (γ i') * (if js i = js i' then C₁ i i' else 0) +
      γ i * γ i' * (if js i = js i' ∧ isReal (js i) then C₂ i i' else 0)).re

end NodeCLT

/-! ## The targets -/

/-- **Round 3c, block P1.** The limit objects exist: a probability space, `2m` independent white
noises, and analytic versions of `𝒢_j` on `Re z > 0`. -/
theorem limitObjectExists : LimitObjectExists := by
  intro (m : ℕ) (isReal : Fin m → Prop)
  obtain ⟨Ω, mΩ, μ, hμ, Wn, hWn⟩ := whiteNoiseExists (2 * m)
  obtain ⟨hmeas, hdiff, hdom⟩ := noiseKernelDominated
  have key : ∀ j : Fin m, ∃ G : ℂ → Ω → ℂ,
      Measurable[MeasurableSpace.prod mΩ (borel ℂ)] (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᵐ (x : Ω) ∂μ, DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) ∧
      ∀ z : ℂ, 0 < z.re → G z =ᵐ[μ] noiseGval isReal Wn j (noiseKernel z) := by
    intro (j : Fin m)
    exact noiseGVersion Ω μ hμ m Wn hWn isReal j noiseKernel
      (fun (z : ℂ) _ => hmeas z) (fun (u : ℝ) _ => (hdiff u).differentiableOn) hdom mΩ le_rfl
      (fun (z : ℂ) _ (a : Fin (2 * m)) _ => ⟨hWn.meas a _, hWn.meas a _⟩)
  choose G hG1 hG2 hG3 using key
  exact ⟨Ω, mΩ, μ, hμ, Wn, G, hWn, hG1, hG2,
    fun (j : Fin m) (z : ℂ) (hz : 0 < z.re) => hG3 j z hz⟩

open NodeCLT in
/-- **Round 3c, block P1.** Joint convergence of `(G_{j_k,X}(1 + i t_k))_k` in distribution to
`(𝒢_{j_k}(1 + i t_k))_k` (the nodes of the proof of Proposition 5.1). -/
theorem nodeCLT : NodeCLT := by
  intro (m : ℕ) (A : ArithData m) hA (C₀ : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ) hT hw (Ω : Type) _
    (μ : Measure Ω) _ (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hWn (n : ℕ) (js : Fin n → Fin m)
    (ts : Fin n → ℝ)
  have hV' : AEMeasurable
      (fun (x : Ω) (k : Fin n) => noiseG A.isReal Wn (js k) (1 + (ts k : ℂ) * I) x) μ :=
    (Measurable.of_eval fun (k : Fin n) =>
      measurable_noiseG hWn A.isReal (js k) (1 + (ts k : ℂ) * I)).aemeasurable
  refine (cramerWoldVarying n (fun _ : ℝ => ℤ) (fun X : ℝ => auxProb (w X) X) Ω μ).2 _ _
    (fun X : ℝ => (measurable_of_countable _).aemeasurable) hV' (fun γ : Fin n → ℂ => ?_)
  -- the variance of the functional `∑_k Re(γ_k ·)`
  set σ2 : ℝ := varForm A.isReal js γ
    (fun i i' : Fin n => logCov (1 + (ts i : ℂ) * I) ((starRingEnd ℂ) (1 + (ts i' : ℂ) * I)))
    (fun i i' : Fin n => logCov (1 + (ts i : ℂ) * I) (1 + (ts i' : ℂ) * I)) with hσ2
  -- the limit side: `NoiseGLaw` and `NoiseCovFormula`
  have hre : ∀ i : Fin n, 0 < (1 + (ts i : ℂ) * I).re := fun (i : Fin n) => by simp
  have hκ : ∀ i : Fin n,
      MemLp (noiseKernel (1 + (ts i : ℂ) * I)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun (i : Fin n) => noiseKernelBound.1 _ (hre i)
  have hlaw : HasLaw (fun x : Ω => ∑ i : Fin n,
        (γ i * noiseG A.isReal Wn (js i) (1 + (ts i : ℂ) * I) x).re)
      (gaussianReal 0 (Real.toNNReal (varForm A.isReal js γ
        (fun i i' : Fin n => ∫ u in Ioi (0 : ℝ), noiseKernel (1 + (ts i : ℂ) * I) u *
          (starRingEnd ℂ) (noiseKernel (1 + (ts i' : ℂ) * I) u))
        (fun i i' : Fin n => ∫ u in Ioi (0 : ℝ),
          noiseKernel (1 + (ts i : ℂ) * I) u * noiseKernel (1 + (ts i' : ℂ) * I) u)))) μ :=
    noiseGLaw Ω μ m Wn hWn A.isReal n js (fun i : Fin n => noiseKernel (1 + (ts i : ℂ) * I)) γ hκ
  have hC₁ : (fun i i' : Fin n => ∫ u in Ioi (0 : ℝ), noiseKernel (1 + (ts i : ℂ) * I) u *
      (starRingEnd ℂ) (noiseKernel (1 + (ts i' : ℂ) * I) u)) =
      fun i i' : Fin n => logCov (1 + (ts i : ℂ) * I) ((starRingEnd ℂ) (1 + (ts i' : ℂ) * I)) :=
    funext fun (i : Fin n) => funext fun (i' : Fin n) => (noiseCovFormula _ _ (hre i) (hre i')).1
  have hC₂ : (fun i i' : Fin n => ∫ u in Ioi (0 : ℝ),
      noiseKernel (1 + (ts i : ℂ) * I) u * noiseKernel (1 + (ts i' : ℂ) * I) u) =
      fun i i' : Fin n => logCov (1 + (ts i : ℂ) * I) (1 + (ts i' : ℂ) * I) :=
    funext fun (i : Fin n) => funext fun (i' : Fin n) => (noiseCovFormula _ _ (hre i) (hre i')).2
  rw [hC₁, hC₂, ← hσ2] at hlaw
  -- the arithmetic side: the hypotheses of `CharSumCLT`
  have hsupp : ∀ (X : ℝ) (p : ℕ), (¬ p.Prime ∨ cutoffY X < p) →
      coefV A js ts γ (cutoffY X) (1 / T X) p = 0 := by
    intro (X : ℝ) (p : ℕ) hp
    rw [coefV, ite_eq_right]
    rintro ⟨h1, h2⟩
    rcases hp with hp | hp
    · exact hp h1
    · omega
  have hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ p : ℕ,
      |coefV A js ts γ (cutoffY X) (1 / T X) p| ≤ ε := by
    intro (ε : ℝ) hε
    set M : ℝ := ∑ k : Fin n, ‖γ k‖ * (A.H * (2 * |ts k|)) with hM
    have ha0 : Tendsto (fun X : ℝ => 1 / T X * M) atTop (𝓝 0) := by
      have := ((Transform.inv_T_tendsto hT).mono_right nhdsWithin_le_nhds).mul_const M
      rwa [zero_mul] at this
    filter_upwards [hT.1.eventually_gt_atTop 0, (tendsto_order.1 ha0).2 ε hε]
      with (X : ℝ) hX hXε (p : ℕ)
    have ha : 0 ≤ 1 / T X := (one_div_pos.mpr hX).le
    rw [coefV]
    split_ifs with hp
    · calc |∑ k : Fin n, (γ k * A.b (js k) p 1 * hcoef (1 / T X) p (1 + (ts k : ℂ) * I)).re|
          ≤ ∑ k : Fin n, |(γ k * A.b (js k) p 1 * hcoef (1 / T X) p (1 + (ts k : ℂ) * I)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin n, ‖γ k‖ * (A.H * (2 * (1 / T X) * |ts k|)) := by
            refine Finset.sum_le_sum fun (k : Fin n) _ => ?_
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hA.bound (js k) p 1 hp.1 le_rfl)
              (norm_hcoef_le _ ha p hp.1.pos _) (norm_nonneg _) (Nat.cast_nonneg _))
              (norm_nonneg _)
        _ = 1 / T X * M := by
            rw [hM, Finset.mul_sum]
            refine Finset.sum_congr rfl fun (k : Fin n) _ => ?_
            ring
        _ ≤ ε := hXε.le
    · rw [abs_zero]
      exact hε.le
  -- `∑_p v_p² → σ²` by `ArithCovariance` at the pairs `(t_k, t_{k'})`
  have hmem : ∀ k k' : Fin n,
      (ts k, ts k') ∈ Icc (-(|ts k| + |ts k'|)) (|ts k| + |ts k'|) ×ˢ
        Icc (-(|ts k| + |ts k'|)) (|ts k| + |ts k'|) := fun (k k' : Fin n) =>
    Set.mk_mem_prod (abs_le.mp (le_add_of_nonneg_right (abs_nonneg _)))
      (abs_le.mp (le_add_of_nonneg_left (abs_nonneg _)))
  have hS1 : ∀ k k' : Fin n, Tendsto (fun X : ℝ =>
      ∑ p ∈ (Finset.range (cutoffY X + 1)).filter Nat.Prime,
        A.b (js k) p 1 * (starRingEnd ℂ) (A.b (js k') p 1) *
          hcoef (1 / T X) p (1 + (ts k : ℂ) * I) *
            (starRingEnd ℂ) (hcoef (1 / T X) p (1 + (ts k' : ℂ) * I))) atTop
      (𝓝 (if js k = js k' then
        logCov (1 + (ts k : ℂ) * I) ((starRingEnd ℂ) (1 + (ts k' : ℂ) * I)) else 0)) := by
    intro (k : Fin n) (k' : Fin n)
    have h := (arithCovariance m A hA (js k) (js k') (|ts k| + |ts k'|)
      (fun X : ℝ => 1 / T X) cutoffY (Transform.inv_T_tendsto hT) cutoff_one_le
      (cutoff_gap hT)).1.tendsto_at (hmem k k')
    exact h
  have hS2 : ∀ k k' : Fin n, Tendsto (fun X : ℝ =>
      ∑ p ∈ (Finset.range (cutoffY X + 1)).filter Nat.Prime,
        A.b (js k) p 1 * A.b (js k') p 1 * hcoef (1 / T X) p (1 + (ts k : ℂ) * I) *
          hcoef (1 / T X) p (1 + (ts k' : ℂ) * I)) atTop
      (𝓝 (if js k = js k' ∧ A.isReal (js k) then
        logCov (1 + (ts k : ℂ) * I) (1 + (ts k' : ℂ) * I) else 0)) := by
    intro (k : Fin n) (k' : Fin n)
    have h := (arithCovariance m A hA (js k) (js k') (|ts k| + |ts k'|)
      (fun X : ℝ => 1 / T X) cutoffY (Transform.inv_T_tendsto hT) cutoff_one_le
      (cutoff_gap hT)).2.tendsto_at (hmem k k')
    have e : (if js k = js k' ∧ A.isReal (js k) then
        logCov (1 + (ts k : ℂ) * I) (1 + (ts k' : ℂ) * I) else 0) =
        (if js k = js k' ∧ A.isReal (js k') then
          logCov (1 + (ts k : ℂ) * I) (1 + (ts k' : ℂ) * I) else 0) := by
      by_cases hk : js k = js k'
      · rw [hk]
      · simp [hk]
    rw [e]
    exact h
  have hsum : Tendsto (fun X : ℝ => ∑ p ∈ Finset.range (cutoffY X + 1),
      coefV A js ts γ (cutoffY X) (1 / T X) p ^ (2 : ℕ)) atTop (𝓝 σ2) := by
    simp_rw [sum_sq_coefV]
    rw [hσ2, varForm]
    refine tendsto_finsetSum _ fun (k : Fin n) _ => tendsto_finsetSum _ fun (k' : Fin n) _ => ?_
    exact ((Complex.continuous_re.tendsto _).comp
      (((hS1 k k').const_mul _).add ((hS2 k k').const_mul _))).const_mul _
  -- conclusion: `CharSumCLT`, then the law of the limit
  have h1 := charSumCLT C₀ σ2 w cutoffY
    (fun (X : ℝ) (p : ℕ) => coefV A js ts γ (cutoffY X) (1 / T X) p) hw hsupp cutoff_pow_le
    hmax hsum
  have h2 := tendstoInDistLawCongr ℝ (fun _ : ℝ => ℤ) (fun X : ℝ => auxProb (w X) X) ℝ
    (gaussianReal 0 σ2.toNNReal) Ω μ _ _ _ h1 hlaw.aemeasurable
    (by rw [hlaw.map_eq, Measure.map_id'])
  refine TendstoInDistribution.congr (fun (X : ℝ) => Eventually.of_forall fun (D : ℤ) => ?_)
    (EventuallyEq.refl _ _) h2
  exact (functional_eq A js ts γ (cutoffY X) (1 / T X) D).symm

end

end LocalSigns
