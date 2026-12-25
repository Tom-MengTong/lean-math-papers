import LocalSigns.Interfaces3b

/-!
# Block E of round 3b: the limit process (`Lemma52.lean`)

Round 3b of stage 3, block E. Proves the six targets of the "Block E" section
of `Interfaces3b.lean`, without hypotheses:

* `noiseGLaw : NoiseGLaw`. Almost surely (`ae_W_reim`, from `WhiteNoise.ae_linear` and
  `WhiteNoise.ae_smul`), `Re(γ_i 𝒢_i)` is the coefficient-1 white-noise sum
  `W_{2j}(c_R Re(γ_i κ_i)) + W_{2j+1}(-c_I Im(γ_i κ_i))`, `j = js i`, with `(c_R, c_I) = (1, 0)`
  at a real index and `(1/√2, 1/√2)` at a complex index (`ae_sum_ker`). `WhiteNoise.hasLaw_sum`
  over `Fin n × Fin 2` gives the law. Its variance is the stated one (`variance_eq`): the noises
  `2j + a` and `2j' + a'` agree only for `j = j'`, `a = a'`, and with `A = γκ`, `B = γ'κ'`,
  `Re(γ γ̄' ∫ κ κ̄') = ∫ Re A Re B + ∫ Im A Im B`, `Re(γ γ' ∫ κ κ') = ∫ Re A Re B - ∫ Im A Im B`
  (`re_integral_conj`, `re_integral_mul`). The case `n = 0` needs no separate treatment.
* `noiseKernelDominated : NoiseKernelDominated`. For `Re z > 0` take `r = Re z / 2` and
  `c = min (Re z / 2) 1`. On the ball `Re w ≥ c`, so `|e^{-wu} - e^{-u}| ≤ u e^{-cu} |1 - w|`
  (`NoiseCov.norm_cexp_sub_le`) and `|k_w(u)| ≤ (|1 - z| + Re z / 2) √u e^{-cu}`, a function in
  `L²(0,∞)` (`integrableOn_rpow_mul_exp_neg_mul_rpow`). No split at `u = 1` is needed.
* `noiseGVersion : NoiseGVersion`. `analyticVersion_holds` on `U = {Re z > 0}` for the noise `2j`
  and, at a complex index, for `2j + 1`; the version is `G₀`, or `(G₀ + i G₁) / √2`. The ambient
  σ-algebra is passed explicitly (`@analyticVersion_holds Ω mΩ`), since after `intro mS` the
  sub-σ-algebra `mS` is the most recent local instance.
* `momentToAdmissible : MomentToAdmissible`. If `E|F(z)|² ≤ C (2 + |z|)^N` on `Re z ≥ η`, Tonelli
  on `Ω × {Re z ≥ η}` for `|F|² (1 + |z|)^{-(N+3)}`, with `C (2+t)^N ≤ C⁺ 2^N (1+t)^N` and the
  integrability of `(1 + |z|)^{-3}` on `ℂ` (`integrable_one_add_norm`, `finrank ℝ ℂ = 2 < 3`),
  gives almost sure square integrability against `(1 + |z|)^{-(N+3)}` on `Re z ≥ η`
  (`ae_integrableOn_of_moment`). With `η = 1/(k+1)` for all `k` at once (`ae_all_iff`), this
  holds on every half-plane `Re z ≥ η > 0`, and `polyGrowthOfL2` concludes.
* `lemma52Core : Lemma52Core`. `E|z^θ e^{G(z)}|² = |z|^{2θ} E e^{2 Re G(z)} = |z|^{2θ} e^{2v(z)}`
  (`mgf_gaussianReal`; `e^{2 Re G}` is integrable because its integral, the moment generating
  function at `2`, is nonzero) (`lintegral_norm_sq_cpow_mul_exp`). On `Re z ≥ η`,
  `|z|^{2θ} ≤ K (2 + |z|)^N` (for `θ < 0` from `|z| ≥ η`, `rpow_sq_le`) and
  `e^{2v} ≤ e^{2C⁺} (2 + |z|)^{⌈2C⁺⌉}` (`exp_two_mul_le`). Then `momentToAdmissible` for
  `F z x = z^θ e^{G z x}`, jointly measurable since `cpow` is measurable.
* `lemma52 : Lemma52`. `noiseGLaw` with `n = 1`, `γ = 1` (`hasLaw_re_noiseGval`) gives
  `Re 𝒢_j(k_z) ~ N(0, varOne)` with `varOne ≤ ∫ |k_z|²` (`varOne_le`, no integrability needed);
  the law transfers to `Re G(z)` by the almost sure equality, and `lemma52Core` applies with
  `v z = (varOne isReal j (k z))⁺` for every `z`.

All six targets are proved; nothing remains. Helper declarations are in the namespace
`LocalSigns.Lemma52`. Every bound variable in a statement has an explicit type.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## `NoiseGLaw` -/

namespace Lemma52

section Law

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- `W(α Re κ + β Im κ) = α W(Re κ) + β W(Im κ)` almost surely. -/
lemma ae_W_reim (hW : IsWhiteNoise μ K W) (a : Fin K) (κ : ℝ → ℂ)
    (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) (α β : ℝ) :
    W a (fun u : ℝ => α * (κ u).re + β * (κ u).im) =ᵐ[μ]
      fun x : Ω => α * W a (fun u : ℝ => (κ u).re) x + β * W a (fun u : ℝ => (κ u).im) x := by
  have hre : MemLp (fun u : ℝ => (κ u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.re
  have him : MemLp (fun u : ℝ => (κ u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.im
  have h1 := WhiteNoise.ae_linear hW a (fun u : ℝ => α * (κ u).re) (fun u : ℝ => (κ u).im) β
    (hre.const_mul α) him
  have h2 := WhiteNoise.ae_smul hW a (fun u : ℝ => (κ u).re) α hre
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]

end Law

/-- The coefficient of the first noise: `1` at a real index, `1/√2` at a complex index. -/
def cR {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) : ℝ :=
  if isReal j then 1 else (Real.sqrt 2)⁻¹

/-- The coefficient of the second noise: `0` at a real index, `1/√2` at a complex index. -/
def cI {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) : ℝ :=
  if isReal j then 0 else (Real.sqrt 2)⁻¹

/-- The noise `2 (js i) + a` of the part `a` of the summand `i`. -/
def idx {m n : ℕ} (js : Fin n → Fin m) (p : Fin n × Fin 2) : Fin (2 * m) :=
  ⟨2 * (js p.1 : ℕ) + (p.2 : ℕ), by have := (js p.1).isLt; have := p.2.isLt; omega⟩

/-- The real kernel of the part `a` of the summand `i`: `c_R Re(γ_i κ_i)` for `a = 0`,
`-c_I Im(γ_i κ_i)` for `a = 1`. -/
def ker {m n : ℕ} (isReal : Fin m → Prop) (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ)
    (γ : Fin n → ℂ) (p : Fin n × Fin 2) : ℝ → ℝ :=
  ![fun u : ℝ => cR isReal (js p.1) * (γ p.1 * κs p.1 u).re,
    fun u : ℝ => -(cI isReal (js p.1) * (γ p.1 * κs p.1 u).im)] p.2

/-- `Re(γ 𝒢)` in terms of the four real white-noise values. -/
lemma re_mul_noiseGval {Ω : Type} {m : ℕ} (isReal : Fin m → Prop)
    (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (j : Fin m) (κ : ℝ → ℂ) (γ : ℂ) (x : Ω) :
    (γ * noiseGval isReal W j κ x).re =
      cR isReal j * (γ.re * W ⟨2 * j, by omega⟩ (fun u : ℝ => (κ u).re) x -
        γ.im * W ⟨2 * j, by omega⟩ (fun u : ℝ => (κ u).im) x) +
      cI isReal j * (-γ.im * W ⟨2 * j + 1, by omega⟩ (fun u : ℝ => (κ u).re) x -
        γ.re * W ⟨2 * j + 1, by omega⟩ (fun u : ℝ => (κ u).im) x) := by
  by_cases hj : isReal j
  · simp only [noiseGval, cR, cI, ite_eq_left hj, cW]
    simp [Complex.mul_re]
  · simp only [noiseGval, cR, cI, ite_eq_right hj, cW]
    rw [← mul_div_assoc, Complex.div_ofReal_re]
    simp [Complex.mul_re, Complex.mul_im]
    field_simp
    ring

lemma idx_zero {m n : ℕ} (js : Fin n → Fin m) (i : Fin n) :
    idx js (i, 0) = ⟨2 * (js i : ℕ), by omega⟩ := Fin.ext (by simp [idx])

lemma idx_one {m n : ℕ} (js : Fin n → Fin m) (i : Fin n) :
    idx js (i, 1) = ⟨2 * (js i : ℕ) + 1, by omega⟩ := Fin.ext (by simp [idx])

lemma ker_zero {m n : ℕ} (isReal : Fin m → Prop) (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ)
    (γ : Fin n → ℂ) (i : Fin n) :
    ker isReal js κs γ (i, 0) = fun u : ℝ =>
      (cR isReal (js i) * (γ i).re) * (κs i u).re +
        (-(cR isReal (js i) * (γ i).im)) * (κs i u).im := by
  funext u
  simp [ker, Complex.mul_re]
  ring

lemma ker_one {m n : ℕ} (isReal : Fin m → Prop) (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ)
    (γ : Fin n → ℂ) (i : Fin n) :
    ker isReal js κs γ (i, 1) = fun u : ℝ =>
      (-(cI isReal (js i) * (γ i).im)) * (κs i u).re +
        (-(cI isReal (js i) * (γ i).re)) * (κs i u).im := by
  funext u
  simp [ker, Complex.mul_im]
  ring

lemma memLp_ker {m n : ℕ} (isReal : Fin m → Prop) (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ)
    (γ : Fin n → ℂ) (hκ : ∀ i : Fin n, MemLp (κs i) 2 (volume.restrict (Ioi (0 : ℝ))))
    (p : Fin n × Fin 2) : MemLp (ker isReal js κs γ p) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨i, a⟩ := p
  have h1 : MemLp (fun u : ℝ => γ i * κs i u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (hκ i).const_mul (γ i)
  fin_cases a
  · exact h1.re.const_mul _
  · exact (h1.im.const_mul _).neg

section Law2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
  {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}

/-- The combination is almost surely the coefficient-1 white-noise sum over `Fin n × Fin 2`. -/
lemma ae_sum_ker (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) {n : ℕ}
    (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ) (γ : Fin n → ℂ)
    (hκ : ∀ i : Fin n, MemLp (κs i) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (fun x : Ω => ∑ i : Fin n, (γ i * noiseGval isReal W (js i) (κs i) x).re) =ᵐ[μ]
      fun x : Ω => ∑ p : Fin n × Fin 2, W (idx js p) (ker isReal js κs γ p) x := by
  have h : ∀ i : Fin n, ∀ᵐ x ∂μ, W (idx js (i, 0)) (ker isReal js κs γ (i, 0)) x +
      W (idx js (i, 1)) (ker isReal js κs γ (i, 1)) x =
        (γ i * noiseGval isReal W (js i) (κs i) x).re := by
    intro (i : Fin n)
    rw [idx_zero, idx_one, ker_zero, ker_one]
    filter_upwards [ae_W_reim hW _ (κs i) (hκ i) (cR isReal (js i) * (γ i).re)
        (-(cR isReal (js i) * (γ i).im)),
      ae_W_reim hW _ (κs i) (hκ i) (-(cI isReal (js i) * (γ i).im))
        (-(cI isReal (js i) * (γ i).re))] with x hx1 hx2
    rw [hx1, hx2, re_mul_noiseGval]
    ring
  filter_upwards [Filter.eventually_all.2 h] with x hx
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun (i : Fin n) _ => ?_
  rw [Fin.sum_univ_two, hx i]

end Law2

lemma idx_eq_iff {m n : ℕ} (js : Fin n → Fin m) (p q : Fin n × Fin 2) :
    idx js p = idx js q ↔ js p.1 = js q.1 ∧ p.2 = q.2 := by
  have hp := p.2.isLt
  have hq := q.2.isLt
  simp only [idx, Fin.ext_iff]
  omega

/-- `Re(γ γ̄' ∫ κ κ̄') = ∫ Re A Re B + ∫ Im A Im B` with `A = γκ`, `B = γ'κ'`. -/
lemma re_integral_conj (κ κ' : ℝ → ℂ) (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hκ' : MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ)))) (γ γ' : ℂ) :
    (γ * (starRingEnd ℂ) γ' * ∫ u in Ioi (0 : ℝ), κ u * (starRingEnd ℂ) (κ' u)).re =
      (∫ u in Ioi (0 : ℝ), (γ * κ u).re * (γ' * κ' u).re) +
        ∫ u in Ioi (0 : ℝ), (γ * κ u).im * (γ' * κ' u).im := by
  have hint : Integrable (fun u : ℝ => κ u * (starRingEnd ℂ) (κ' u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hκ.integrable_mul hκ'.star
  have hA : MemLp (fun u : ℝ => γ * κ u) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.const_mul γ
  have hB : MemLp (fun u : ℝ => γ' * κ' u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hκ'.const_mul γ'
  have hP : Integrable (fun u : ℝ => (γ * κ u).re * (γ' * κ' u).re)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hA.re.integrable_mul hB.re
  have hQ : Integrable (fun u : ℝ => (γ * κ u).im * (γ' * κ' u).im)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hA.im.integrable_mul hB.im
  rw [← integral_const_mul, ← integral_add hP hQ]
  have h := integral_re (hint.const_mul (γ * (starRingEnd ℂ) γ'))
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `Re(γ γ' ∫ κ κ') = ∫ Re A Re B - ∫ Im A Im B` with `A = γκ`, `B = γ'κ'`. -/
lemma re_integral_mul (κ κ' : ℝ → ℂ) (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hκ' : MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ)))) (γ γ' : ℂ) :
    (γ * γ' * ∫ u in Ioi (0 : ℝ), κ u * κ' u).re =
      (∫ u in Ioi (0 : ℝ), (γ * κ u).re * (γ' * κ' u).re) -
        ∫ u in Ioi (0 : ℝ), (γ * κ u).im * (γ' * κ' u).im := by
  have hint : Integrable (fun u : ℝ => κ u * κ' u) (volume.restrict (Ioi (0 : ℝ))) :=
    hκ.integrable_mul hκ'
  have hA : MemLp (fun u : ℝ => γ * κ u) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.const_mul γ
  have hB : MemLp (fun u : ℝ => γ' * κ' u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hκ'.const_mul γ'
  have hP : Integrable (fun u : ℝ => (γ * κ u).re * (γ' * κ' u).re)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hA.re.integrable_mul hB.re
  have hQ : Integrable (fun u : ℝ => (γ * κ u).im * (γ' * κ' u).im)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hA.im.integrable_mul hB.im
  rw [← integral_const_mul, ← integral_sub hP hQ]
  have h := integral_re (hint.const_mul (γ * γ'))
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
  simp only [Complex.mul_re, Complex.mul_im]
  ring

/-- The variance of the white-noise sum is the variance stated in `NoiseGLaw`. -/
lemma variance_eq {m n : ℕ} (isReal : Fin m → Prop) (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ)
    (γ : Fin n → ℂ) (hκ : ∀ i : Fin n, MemLp (κs i) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (∑ p : Fin n × Fin 2, ∑ q : Fin n × Fin 2, if idx js p = idx js q then
        ∫ u in Ioi (0 : ℝ), ker isReal js κs γ p u * ker isReal js κs γ q u else 0) =
      ∑ i : Fin n, ∑ i' : Fin n, (1 / 2 : ℝ) *
        (γ i * (starRingEnd ℂ) (γ i') * (if js i = js i' then
            ∫ u in Ioi (0 : ℝ), κs i u * (starRingEnd ℂ) (κs i' u) else 0) +
          γ i * γ i' * (if js i = js i' ∧ isReal (js i) then
            ∫ u in Ioi (0 : ℝ), κs i u * κs i' u else 0)).re := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun (i : Fin n) _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (i' : Fin n) _ => ?_
  simp only [Fin.sum_univ_two, idx_eq_iff]
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [h01, h10, and_false, and_true, ite_false, add_zero, zero_add]
  by_cases hj : js i = js i'
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
    have hcR : cR isReal (js i') = cR isReal (js i) := by rw [hj]
    have hcI : cI isReal (js i') = cI isReal (js i) := by rw [hj]
    simp only [ker, Matrix.cons_val_zero, Matrix.cons_val_one, hcR, hcI]
    rw [Complex.add_re, re_integral_conj _ _ (hκ i) (hκ i')]
    by_cases hr : isReal (js i)
    · rw [ite_eq_left ⟨hj, hr⟩, re_integral_mul _ _ (hκ i) (hκ i')]
      simp only [cR, cI, ite_eq_left hr, one_mul, zero_mul, neg_zero, mul_zero, integral_zero]
      ring
    · rw [ite_eq_right (fun h : js i = js i' ∧ isReal (js i) => hr h.2), mul_zero,
        Complex.zero_re, add_zero]
      simp only [cR, cI, ite_eq_right hr]
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      have e1 : ∀ u : ℝ, (Real.sqrt 2)⁻¹ * (γ i * κs i u).re *
          ((Real.sqrt 2)⁻¹ * (γ i' * κs i' u).re) =
          (1 / 2 : ℝ) * ((γ i * κs i u).re * (γ i' * κs i' u).re) := by
        intro (u : ℝ)
        rw [← h2]
        ring
      have e2 : ∀ u : ℝ, -((Real.sqrt 2)⁻¹ * (γ i * κs i u).im) *
          -((Real.sqrt 2)⁻¹ * (γ i' * κs i' u).im) =
          (1 / 2 : ℝ) * ((γ i * κs i u).im * (γ i' * κs i' u).im) := by
        intro (u : ℝ)
        rw [← h2]
        ring
      simp only [e1, e2, integral_const_mul]
      ring
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj,
      ite_eq_right (fun h : js i = js i' ∧ isReal (js i) => hj h.1)]
    simp

end Lemma52

open Lemma52 in
/-- **Round 3b, block E.** A real linear combination `∑_i Re(γ_i 𝒢_i)` of white-noise values
with square-integrable kernels is a centered Gaussian of the stated variance. -/
theorem noiseGLaw : NoiseGLaw := by
  intro (Ω : Type) _ (μ : Measure Ω) (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (n : ℕ) (js : Fin n → Fin m) (κs : Fin n → ℝ → ℂ) (γ : Fin n → ℂ)
    hκ
  have h := WhiteNoise.hasLaw_sum hW (idx js) (ker isReal js κs γ) (memLp_ker isReal js κs γ hκ)
  rw [variance_eq isReal js κs γ hκ] at h
  exact h.congr (ae_sum_ker hW isReal js κs γ hκ)

/-! ## `NoiseKernelDominated` -/

namespace Lemma52

lemma measurable_noiseKernel (z : ℂ) : Measurable (noiseKernel z) := by
  unfold noiseKernel
  fun_prop

lemma differentiable_noiseKernel (u : ℝ) :
    Differentiable ℂ (fun z : ℂ => noiseKernel z u) := by
  unfold noiseKernel
  fun_prop

/-- `√u e^{-cu} ∈ L²(0,∞)` for `c > 0`. -/
lemma memLp_sqrt_mul_exp (c : ℝ) (hc : 0 < c) :
    MemLp (fun u : ℝ => Real.sqrt u * Real.exp (-c * u)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.sqrt u * Real.exp (-c * u))
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  rw [memLp_two_iff_integrable_sq hmeas]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2 * c)
    (by norm_num) (by norm_num) (by linarith)
  refine h.congr_fun (fun (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) ≤ u := le_of_lt hu
  simp only [Real.rpow_one]
  rw [mul_pow, Real.sq_sqrt hu', ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- `|k_w(u)| ≤ |1 - w| √u e^{-cu}` for `c ≤ Re w`, `c ≤ 1`. -/
lemma norm_noiseKernel_le (w : ℂ) (c : ℝ) (hc : c ≤ w.re) (hc1 : c ≤ 1) (u : ℝ) (hu : 0 < u) :
    ‖noiseKernel w u‖ ≤ ‖1 - w‖ * (Real.sqrt u * Real.exp (-c * u)) := by
  have h := NoiseCov.norm_cexp_sub_le w 1 c hc (by simpa using hc1) u hu.le
  rw [one_mul] at h
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  rw [noiseKernel, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
  calc _ ≤ u * Real.exp (-c * u) * ‖1 - w‖ := h
    _ = (Real.sqrt u * Real.sqrt u) * Real.exp (-c * u) * ‖1 - w‖ := by
      rw [Real.mul_self_sqrt hu.le]
    _ = ‖1 - w‖ * (Real.sqrt u * Real.exp (-c * u)) * Real.sqrt u := by ring

end Lemma52

open Lemma52 in
/-- **Round 3b, block E.** The kernel of (5.1) satisfies the hypotheses of `AnalyticVersion` on
`Re z > 0`. -/
theorem noiseKernelDominated : NoiseKernelDominated := by
  refine ⟨measurable_noiseKernel, differentiable_noiseKernel, fun (z : ℂ) (hz : 0 < z.re) => ?_⟩
  set c : ℝ := min (z.re / 2) 1 with hc_def
  have hc : 0 < c := lt_min (by linarith) one_pos
  refine ⟨z.re / 2, by linarith, fun u : ℝ => (‖1 - z‖ + z.re / 2) *
    (Real.sqrt u * Real.exp (-c * u)), (memLp_sqrt_mul_exp c hc).const_mul _, ?_⟩
  intro (w : ℂ) (hw : w ∈ Metric.ball z (z.re / 2)) (u : ℝ) (hu : 0 < u)
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm _
  rw [sub_re] at hre
  have hwre : c ≤ w.re := by
    have := (abs_le.mp (hre.trans hw.le)).1
    have : z.re / 2 ≤ w.re := by linarith
    exact (min_le_left _ _).trans this
  refine (norm_noiseKernel_le w c hwre (min_le_right _ _) u hu).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc ‖1 - w‖ = ‖(1 - z) + (z - w)‖ := by ring_nf
    _ ≤ ‖1 - z‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ ‖1 - z‖ + z.re / 2 := by rw [norm_sub_rev z w]; linarith

/-! ## `NoiseGVersion` -/

/-- **Round 3b, block E.** Analytic versions of `z ↦ noiseGval isReal W j (k z)` on `Re z > 0`,
measurable for `mS ⊗ Borel(ℂ)`. -/
theorem noiseGVersion : NoiseGVersion := by
  intro (Ω : Type) mΩ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (k : ℂ → ℝ → ℂ) hk_meas hk_hol hk_dom
    (mS : MeasurableSpace Ω) hmS hmeas
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have j0 : 2 * (j : ℕ) < 2 * m := by omega
  have j1 : 2 * (j : ℕ) + 1 < 2 * m := by omega
  -- the ambient σ-algebra `mΩ` is passed explicitly: `mS` is the most recent local instance
  obtain ⟨G₀, hG₀m, hG₀d, hG₀v⟩ := @analyticVersion_holds Ω mΩ μ hμ (2 * m) W hW ⟨2 * j, j0⟩
    {z : ℂ | 0 < z.re} hU k (fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => hk_meas z hz) hk_hol
    (fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => hk_dom z hz) mS hmS
    (fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => hmeas z hz ⟨2 * j, j0⟩ (Or.inl rfl))
  by_cases hj : isReal j
  · refine ⟨G₀, hG₀m, hG₀d, fun (z : ℂ) (hz : 0 < z.re) => ?_⟩
    filter_upwards [hG₀v z hz] with x hx
    rw [hx, noiseGval, ite_eq_left hj]
  · obtain ⟨G₁, hG₁m, hG₁d, hG₁v⟩ := @analyticVersion_holds Ω mΩ μ hμ (2 * m) W hW
      ⟨2 * j + 1, j1⟩ {z : ℂ | 0 < z.re} hU k
      (fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => hk_meas z hz) hk_hol
      (fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => hk_dom z hz) mS hmS
      (fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) =>
        hmeas z hz ⟨2 * j + 1, j1⟩ (Or.inr ⟨hj, rfl⟩))
    refine ⟨fun (z : ℂ) (x : Ω) => (G₀ z x + I * G₁ z x) / (Real.sqrt 2 : ℂ), ?_, ?_, ?_⟩
    · exact (hG₀m.add (hG₁m.const_mul I)).div_const _
    · filter_upwards [hG₀d, hG₁d] with x hx0 hx1
      exact (hx0.add (hx1.const_mul I)).div_const _
    · intro (z : ℂ) (hz : 0 < z.re)
      filter_upwards [hG₀v z hz, hG₁v z hz] with x hx0 hx1
      rw [hx0, hx1, noiseGval, ite_eq_right hj]

/-! ## `MomentToAdmissible` -/

namespace Lemma52

/-- `C (2 + t)^N (1 + t)^{-(N+3)} ≤ max C 0 · 2^N (1 + t)^{-3}` for `t ≥ 0`. -/
lemma weight_le (C : ℝ) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    C * (2 + t) ^ N * ((1 + t) ^ (N + 3))⁻¹ ≤ max C 0 * 2 ^ N * (1 + t) ^ (-(3 : ℝ)) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : C * (2 + t) ^ N ≤ max C 0 * (2 ^ N * (1 + t) ^ N) := by
    calc C * (2 + t) ^ N ≤ max C 0 * (2 + t) ^ N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * (2 ^ N * (1 + t) ^ N) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith) (by linarith) N
  have h3 : (1 + t) ^ (-(3 : ℝ)) = ((1 + t) ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg h1.le]
    norm_cast
  rw [h3]
  calc C * (2 + t) ^ N * ((1 + t) ^ (N + 3))⁻¹
      ≤ max C 0 * (2 ^ N * (1 + t) ^ N) * ((1 + t) ^ (N + 3))⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = max C 0 * 2 ^ N * ((1 + t) ^ (3 : ℕ))⁻¹ := by
        rw [pow_add]
        field_simp

/-- Tonelli: a polynomial bound `C (2 + |z|)^N` for the second moment on `Re z ≥ η` gives,
almost surely, integrability of `|F|² (1 + |z|)^{-(N+3)}` on `Re z ≥ η`. -/
lemma ae_integrableOn_of_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℂ → Ω → ℂ) (hF : Measurable (fun p : Ω × ℂ => F p.2 p.1))
    (η C : ℝ) (N : ℕ)
    (hmom : ∀ z : ℂ, η ≤ z.re →
      ∫⁻ (x : Ω), (‖F z x‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ ≤ ENNReal.ofReal (C * (2 + ‖z‖) ^ N)) :
    ∀ᵐ x ∂μ, IntegrableOn (fun z : ℂ => ‖F z x‖ ^ (2 : ℕ) / (1 + ‖z‖) ^ (N + 3))
      {z : ℂ | η ≤ z.re} volume := by
  set S : Set ℂ := {z : ℂ | η ≤ z.re} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const Complex.measurable_re
  set φ : Ω → ℂ → ℝ≥0∞ := fun (x : Ω) (z : ℂ) =>
    ENNReal.ofReal (‖F z x‖ ^ (2 : ℕ) / (1 + ‖z‖) ^ (N + 3)) with hφ
  have hφm : Measurable (Function.uncurry φ) := by
    apply ENNReal.measurable_ofReal.comp
    exact (hF.norm.pow_const 2).div ((measurable_const.add measurable_snd.norm).pow_const _)
  -- the inner integral in `x`, for `z ∈ S`
  have hin : ∀ z ∈ S, ∫⁻ (x : Ω), φ x z ∂μ ≤
      ENNReal.ofReal (max C 0 * 2 ^ N * (1 + ‖z‖) ^ (-(3 : ℝ))) := by
    intro (z : ℂ) (hz : z ∈ S)
    have e : ∀ x : Ω, φ x z = (‖F z x‖₊ : ℝ≥0∞) ^ (2 : ℕ) *
        ENNReal.ofReal (((1 + ‖z‖) ^ (N + 3))⁻¹) := by
      intro (x : Ω)
      rw [hφ]
      dsimp only
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
      rfl
    simp_rw [e]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    calc (∫⁻ (x : Ω), (‖F z x‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ) *
          ENNReal.ofReal (((1 + ‖z‖) ^ (N + 3))⁻¹)
        ≤ ENNReal.ofReal (C * (2 + ‖z‖) ^ N) * ENNReal.ofReal (((1 + ‖z‖) ^ (N + 3))⁻¹) := by
          gcongr
          exact hmom z hz
      _ = ENNReal.ofReal (C * (2 + ‖z‖) ^ N * ((1 + ‖z‖) ^ (N + 3))⁻¹) :=
          (ENNReal.ofReal_mul' (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (weight_le C N ‖z‖ (norm_nonneg z))
  have hint : Integrable (fun z : ℂ => max C 0 * 2 ^ N * (1 + ‖z‖) ^ (-(3 : ℝ))) volume := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [Complex.finrank_real_complex]
    norm_num
  -- the double integral is finite
  have htot : ∫⁻ (z : ℂ) in S, ∫⁻ (x : Ω), φ x z ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne ?_
    calc ∫⁻ (z : ℂ) in S, ∫⁻ (x : Ω), φ x z ∂μ
        ≤ ∫⁻ (z : ℂ) in S, ENNReal.ofReal (max C 0 * 2 ^ N * (1 + ‖z‖) ^ (-(3 : ℝ))) :=
          setLIntegral_mono' hSm hin
      _ ≤ ∫⁻ (z : ℂ), ENNReal.ofReal (max C 0 * 2 ^ N * (1 + ‖z‖) ^ (-(3 : ℝ))) :=
          setLIntegral_le_lintegral _ _
  rw [← lintegral_lintegral_swap hφm.aemeasurable] at htot
  have hae := ae_lt_top (hφm.lintegral_prod_right' (ν := volume.restrict S)) htot
  filter_upwards [hae] with x hx
  have hFx : Measurable (fun z : ℂ => F z x) := hF.comp measurable_prodMk_left
  refine ⟨((hFx.norm.pow_const 2).div
    ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun (z : ℂ) => by positivity)]
  exact hx

end Lemma52

open Lemma52 in
/-- **Round 3b, block E.** Polynomial growth of the second moment on every half-plane gives
almost surely `LaplaceAdmissible`. -/
theorem momentToAdmissible : MomentToAdmissible := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (F : ℂ → Ω → ℂ) hF hdiff hmom
  have key : ∀ k : ℕ, ∃ M : ℕ, ∀ᵐ x ∂μ,
      IntegrableOn (fun z : ℂ => ‖F z x‖ ^ (2 : ℕ) / (1 + ‖z‖) ^ M)
        {z : ℂ | 1 / ((k : ℝ) + 1) ≤ z.re} volume := by
    intro (k : ℕ)
    obtain ⟨C, N, hCN⟩ := hmom (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨N + 3, ae_integrableOn_of_moment μ F hF _ C N hCN⟩
  choose M hM using key
  filter_upwards [ae_all_iff.2 hM, hdiff] with x hx hdx
  refine polyGrowthOfL2 _ hdx fun (η : ℝ) (hη : 0 < η) => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  exact ⟨M k, (hx k).mono_set fun (z : ℂ) (hz : η ≤ z.re) => hk.le.trans hz⟩

/-! ## `Lemma52Core` -/

namespace Lemma52

lemma coe_nnnorm_eq_ofReal (w : ℂ) : (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖w‖ := by
  rw [ofReal_norm]
  rfl

/-- `t^{2θ} ≤ K (2 + t)^N` for `t ≥ η > 0`. -/
lemma rpow_sq_le (θ η : ℝ) (hη : 0 < η) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, η ≤ t → (t ^ θ) ^ (2 : ℕ) ≤ K * (2 + t) ^ N := by
  by_cases hθ : 0 ≤ θ
  · refine ⟨1, 2 * ⌈θ⌉₊, zero_le_one, fun (t : ℝ) (ht : η ≤ t) => ?_⟩
    have ht0 : 0 ≤ t := hη.le.trans ht
    have h1 : t ^ θ ≤ (2 + t) ^ (⌈θ⌉₊ : ℕ) := by
      calc t ^ θ ≤ (2 + t) ^ θ := Real.rpow_le_rpow ht0 (by linarith) hθ
        _ ≤ (2 + t) ^ ((⌈θ⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil θ)
        _ = (2 + t) ^ (⌈θ⌉₊ : ℕ) := Real.rpow_natCast _ _
    calc (t ^ θ) ^ (2 : ℕ) ≤ ((2 + t) ^ (⌈θ⌉₊ : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg ht0 θ) h1 2
      _ = 1 * (2 + t) ^ (2 * ⌈θ⌉₊) := by rw [one_mul, ← pow_mul, mul_comm]
  · have hθ' : θ < 0 := not_le.mp hθ
    refine ⟨(η ^ θ) ^ (2 : ℕ), 0, by positivity, fun (t : ℝ) (ht : η ≤ t) => ?_⟩
    have h1 : t ^ θ ≤ η ^ θ := Real.rpow_le_rpow_of_nonpos hη ht hθ'.le
    calc (t ^ θ) ^ (2 : ℕ) ≤ (η ^ θ) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg (hη.le.trans ht) θ) h1 2
      _ = (η ^ θ) ^ (2 : ℕ) * (2 + t) ^ (0 : ℕ) := by rw [pow_zero, mul_one]

/-- `e^{2v} ≤ K (2 + t)^N` when `v ≤ C (1 + log(2 + t))`, `t ≥ 0`. -/
lemma exp_two_mul_le (C : ℝ) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ (t v : ℝ), 0 ≤ t → v ≤ C * (1 + Real.log (2 + t)) →
      Real.exp (2 * v) ≤ K * (2 + t) ^ N := by
  set A : ℝ := max C 0 with hA
  refine ⟨Real.exp (2 * A), ⌈2 * A⌉₊, (Real.exp_pos _).le,
    fun (t v : ℝ) (ht : 0 ≤ t) (hv : v ≤ C * (1 + Real.log (2 + t))) => ?_⟩
  have h2t : 0 < 2 + t := by linarith
  have hL : 0 ≤ 1 + Real.log (2 + t) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + t)
    linarith
  have hv' : v ≤ A * (1 + Real.log (2 + t)) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
  calc Real.exp (2 * v) ≤ Real.exp (2 * (A * (1 + Real.log (2 + t)))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (2 * A) * (2 + t) ^ (2 * A) := by
        rw [Real.rpow_def_of_pos h2t, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (2 * A) * (2 + t) ^ ((⌈2 * A⌉₊ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _))
          (Real.exp_pos _).le
    _ = Real.exp (2 * A) * (2 + t) ^ (⌈2 * A⌉₊ : ℕ) := by rw [Real.rpow_natCast]

/-- `E|z^θ e^{Y}|² = |z|^{2θ} e^{2v}` when `Re Y` is centered Gaussian of variance `v`
(Gaussian exponential moments, `mgf_gaussianReal`). -/
lemma lintegral_norm_sq_cpow_mul_exp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℂ) (v : ℝ≥0) (hY : HasLaw (fun x : Ω => (Y x).re) (gaussianReal 0 v) μ) (z : ℂ)
    (θ : ℝ) :
    ∫⁻ (x : Ω), (‖z ^ (θ : ℂ) * Complex.exp (Y x)‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ =
      ENNReal.ofReal ((‖z‖ ^ θ) ^ (2 : ℕ) * Real.exp (2 * (v : ℝ))) := by
  have hmgf := mgf_gaussianReal hY 2
  have hval : Real.exp (0 * 2 + (v : ℝ) * 2 ^ 2 / 2) = Real.exp (2 * (v : ℝ)) := by
    congr 1
    ring
  rw [hval] at hmgf
  have hI : ∫ (x : Ω), Real.exp (2 * (Y x).re) ∂μ = Real.exp (2 * (v : ℝ)) := hmgf
  -- the integral is nonzero, so the integrand is integrable
  have hint : Integrable (fun x : Ω => Real.exp (2 * (Y x).re)) μ := by
    apply Integrable.of_integral_ne_zero
    rw [hI]
    exact (Real.exp_pos _).ne'
  have e : ∀ x : Ω, (‖z ^ (θ : ℂ) * Complex.exp (Y x)‖₊ : ℝ≥0∞) ^ (2 : ℕ) =
      ENNReal.ofReal ((‖z‖ ^ θ) ^ (2 : ℕ)) * ENNReal.ofReal (Real.exp (2 * (Y x).re)) := by
    intro (x : Ω)
    rw [← ENNReal.ofReal_mul (by positivity), coe_nnnorm_eq_ofReal,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    rw [norm_mul, norm_cpow_real, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul]
    norm_num
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun (x : Ω) => (Real.exp_pos _).le), hI,
    ← ENNReal.ofReal_mul (by positivity)]

end Lemma52

open Lemma52 in
/-- **Round 3b, block E.** The core of Lemma 5.2: moment bound and almost sure
`LaplaceAdmissible` for `z^θ e^{G(z)}`. -/
theorem lemma52Core : Lemma52Core := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (G : ℂ → Ω → ℂ) (v : ℂ → ℝ≥0) hG hGd hlaw hv (θ : ℝ)
  have hmom : ∀ η : ℝ, 0 < η → ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, η ≤ z.re →
      ∫⁻ (x : Ω), (‖z ^ (θ : ℂ) * Complex.exp (G z x)‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ ≤
        ENNReal.ofReal (C * (2 + ‖z‖) ^ N) := by
    intro (η : ℝ) (hη : 0 < η)
    obtain ⟨Cv, hCv⟩ := hv η hη
    obtain ⟨K₁, N₁, hK₁, h₁⟩ := rpow_sq_le θ η hη
    obtain ⟨K₂, N₂, hK₂, h₂⟩ := exp_two_mul_le Cv
    refine ⟨K₁ * K₂, N₁ + N₂, fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
    have hz0 : 0 < z.re := hη.trans_le hz
    rw [lintegral_norm_sq_cpow_mul_exp μ (G z) (v z) (hlaw z hz0) z θ]
    apply ENNReal.ofReal_le_ofReal
    have hnz : η ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    calc (‖z‖ ^ θ) ^ (2 : ℕ) * Real.exp (2 * (v z : ℝ))
        ≤ (K₁ * (2 + ‖z‖) ^ N₁) * (K₂ * (2 + ‖z‖) ^ N₂) :=
          mul_le_mul (h₁ ‖z‖ hnz) (h₂ ‖z‖ (v z) (norm_nonneg z) (hCv z hz))
            (Real.exp_pos _).le (by positivity)
      _ = K₁ * K₂ * (2 + ‖z‖) ^ (N₁ + N₂) := by rw [pow_add]; ring
  refine ⟨hmom, ?_⟩
  have hFm : Measurable (fun p : Ω × ℂ => p.2 ^ (θ : ℂ) * Complex.exp (G p.2 p.1)) :=
    (measurable_snd.pow_const _).mul (Complex.measurable_exp.comp hG)
  refine momentToAdmissible Ω μ hμ (fun (z : ℂ) (x : Ω) => z ^ (θ : ℂ) * Complex.exp (G z x))
    hFm ?_ hmom
  filter_upwards [hGd] with x hx
  intro (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re})
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (θ : ℂ)) z :=
    differentiableAt_id.cpow_const (mem_slitPlane_iff.2 (Or.inl hz))
  exact h1.differentiableWithinAt.mul (hx z hz).cexp

/-! ## `Lemma52` -/

namespace Lemma52

/-- The variance of `Re 𝒢_j(κ)`: `(Re ∫ κ κ̄ + 1_{j real} Re ∫ κ²) / 2`. -/
def varOne {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((∫ u in Ioi (0 : ℝ), κ u * (starRingEnd ℂ) (κ u)) +
    (if isReal j then ∫ u in Ioi (0 : ℝ), κ u * κ u else 0)).re

/-- `noiseGLaw` with `n = 1`, `γ = 1`. -/
lemma hasLaw_re_noiseGval {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ} (hW : IsWhiteNoise μ (2 * m) W)
    (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ)
    (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasLaw (fun x : Ω => (noiseGval isReal W j κ x).re)
      (gaussianReal 0 (Real.toNNReal (varOne isReal j κ))) μ := by
  have h := noiseGLaw Ω μ m W hW isReal 1 (fun _ : Fin 1 => j) (fun _ : Fin 1 => κ)
    (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => hκ)
  convert h using 3
  · simp
  · simp [varOne]

/-- `varOne ≤ ∫ |κ|²` (no integrability is needed: `Re ∫ κ κ̄ = ∫ |κ|²` and
`|∫ κ²| ≤ ∫ |κ|²` hold for every `κ`). -/
lemma varOne_le {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ) :
    varOne isReal j κ ≤ ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) := by
  have h1 : (∫ u in Ioi (0 : ℝ), κ u * (starRingEnd ℂ) (κ u)) =
      ((∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun (u : ℝ) => ?_)
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have h2 : (if isReal j then ∫ u in Ioi (0 : ℝ), κ u * κ u else 0).re ≤
      ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) := by
    have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) :=
      integral_nonneg fun (u : ℝ) => by positivity
    by_cases hj : isReal j
    · rw [ite_eq_left hj]
      calc (∫ u in Ioi (0 : ℝ), κ u * κ u).re ≤ ‖∫ u in Ioi (0 : ℝ), κ u * κ u‖ :=
            Complex.re_le_norm _
        _ ≤ ∫ u in Ioi (0 : ℝ), ‖κ u * κ u‖ := norm_integral_le_integral_norm _
        _ = ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) := by
            congr 1
            funext u
            rw [norm_mul, sq]
    · rw [ite_eq_right hj, Complex.zero_re]
      exact hnn
  rw [varOne, Complex.add_re, h1, Complex.ofReal_re]
  linarith

lemma coe_toNNReal_varOne_le {m : ℕ} (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ) :
    ((Real.toNNReal (varOne isReal j κ) : ℝ≥0) : ℝ) ≤ ∫ u in Ioi (0 : ℝ), ‖κ u‖ ^ (2 : ℕ) := by
  rw [Real.coe_toNNReal']
  exact max_le (varOne_le isReal j κ) (integral_nonneg fun (u : ℝ) => by positivity)

end Lemma52

open Lemma52 in
/-- **Round 3b, block E.** **Lemma 5.2** for a version `G` of `z ↦ noiseGval isReal W j (k z)`
with `‖k_z‖² ≤ C_η (1 + log(2 + |z|))` on `Re z ≥ η`. -/
theorem lemma52 : Lemma52 := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (k : ℂ → ℝ → ℂ) hk hkb (G : ℂ → Ω → ℂ) hG hGd hGv
    (θ : ℝ)
  refine lemma52Core Ω μ hμ G (fun z : ℂ => Real.toNNReal (varOne isReal j (k z))) hG hGd
    (fun (z : ℂ) (hz : 0 < z.re) => ?_) (fun (η : ℝ) (hη : 0 < η) => ?_) θ
  · refine (hasLaw_re_noiseGval hW isReal j (k z) (hk z hz)).congr ?_
    filter_upwards [hGv z hz] with x hx
    rw [hx]
  · obtain ⟨C, hC⟩ := hkb η hη
    exact ⟨C, fun (z : ℂ) (hz : η ≤ z.re) =>
      (coe_toNNReal_varOne_le isReal j (k z)).trans (hC z hz)⟩

end

end LocalSigns
