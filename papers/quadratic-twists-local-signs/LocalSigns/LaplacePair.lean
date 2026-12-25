import LocalSigns.Interfaces2

/-!
# The complex-analytic core of the pairing `lapPair`

Proofs of the four `LaplacePair.lean` targets of `Interfaces2.lean`:

* `testLaplaceDecay : TestLaplaceDecay`. Integration by parts gives
  `Λ_{φ^{(k)}}(z) = (-z)^k Λ_φ(z)`; for `Re z ≥ 0` and `v ≤ B`, `|e^{zv}| ≤ e^{B Re z}`, so
  `|Λ_ψ(z)| ≤ e^{B Re z} ∫ |ψ|`; and `(1 + |z|)^k ≤ 2^k (1 + |z|^k)`.
* `testLaplaceEntire : TestLaplaceEntire`: differentiation under the integral sign, dominated
  on the ball `|z - z₀| < 1` by `e^{(|z₀|+1)|v|} |v| |φ(v)|`.
* `lapPairIntegrable : LapPairIntegrable`: on a strip `0 < a ≤ Re z ≤ b` the integrand is
  `O(1/(1 + (Im z)^2))` (polynomial growth of `F` of order `N` against the decay with
  `k = N + 2`); continuity gives measurability.
* `lapPairContourIndep : LapPairContourIndep`: Cauchy's theorem on the rectangle
  `[η, η'] × [-T, T]`; the horizontal sides are `O(1/(1 + T^2))` and the vertical sides tend to
  the integrals over the whole lines as `T → ∞`.

Helper declarations live in the namespace `LocalSigns.LaplacePair`.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace LaplacePair

/-- A function vanishing wherever a compactly supported `ψ` vanishes has compact support. -/
lemma hasCompactSupport_of_vanish {E : Type*} [Zero E] {g : ℝ → E} {ψ : ℝ → ℝ}
    (hψ : HasCompactSupport ψ) (h : ∀ v : ℝ, ψ v = 0 → g v = 0) : HasCompactSupport g :=
  hψ.mono (fun v hv h0 => hv (h v h0))

/-- `g * ψ` is integrable for `g` continuous and `ψ` continuous with compact support. -/
lemma integrable_mul_ofReal {g : ℝ → ℂ} (hg : Continuous g) {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) : Integrable (fun v : ℝ => g v * (ψ v : ℂ)) volume :=
  (hg.mul (continuous_ofReal.comp hψc)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hψs (fun v hv => by simp [hv]))

lemma continuous_exp_mul (z : ℂ) : Continuous (fun v : ℝ => Complex.exp (z * (v : ℂ))) := by
  fun_prop

lemma integrable_exp_mul {ψ : ℝ → ℝ} (hψ : IsTest ψ) (z : ℂ) :
    Integrable (fun v : ℝ => Complex.exp (z * (v : ℂ)) * (ψ v : ℂ)) volume :=
  integrable_mul_ofReal (continuous_exp_mul z) hψ.1.continuous hψ.2

lemma isTest_deriv {ψ : ℝ → ℝ} (hψ : IsTest ψ) : IsTest (deriv ψ) :=
  ⟨(contDiff_infty_iff_deriv.mp hψ.1).2, hψ.2.deriv⟩

lemma isTest_iteratedDeriv {ψ : ℝ → ℝ} (hψ : IsTest ψ) (k : ℕ) : IsTest (iteratedDeriv k ψ) := by
  induction k with
  | zero => simpa using hψ
  | succ k ih => rw [iteratedDeriv_succ]; exact isTest_deriv ih

lemma tsupport_iteratedDeriv_subset (ψ : ℝ → ℝ) (k : ℕ) :
    tsupport (iteratedDeriv k ψ) ⊆ tsupport ψ := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- Integration by parts: `Λ_{ψ'}(z) = -z Λ_ψ(z)`. -/
lemma testLaplace_deriv {ψ : ℝ → ℝ} (hψ : IsTest ψ) (z : ℂ) :
    testLaplace (deriv ψ) z = -(z * testLaplace ψ z) := by
  have hd : Differentiable ℝ ψ := (contDiff_infty_iff_deriv.mp hψ.1).1
  have hψ' := isTest_deriv hψ
  have hu : ∀ v : ℝ, HasDerivAt (fun v : ℝ => Complex.exp (z * (v : ℂ)))
      (Complex.exp (z * (v : ℂ)) * z) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => z * (v : ℂ)) (z * 1) v :=
      ((hasDerivAt_id v).ofReal_comp).const_mul z
    simpa using h1.cexp
  have hv : ∀ v : ℝ, HasDerivAt (fun v : ℝ => (ψ v : ℂ)) ((deriv ψ v : ℝ) : ℂ) v :=
    fun v => (hd v).hasDerivAt.ofReal_comp
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun v : ℝ => Complex.exp (z * (v : ℂ)))
    (v := fun v : ℝ => (ψ v : ℂ))
    (u' := fun v : ℝ => Complex.exp (z * (v : ℂ)) * z)
    (v' := fun v : ℝ => ((deriv ψ v : ℝ) : ℂ))
    (fun v _ => hu v) (fun v _ => hv v) (integrable_exp_mul hψ' z)
    (integrable_mul_ofReal ((continuous_exp_mul z).mul continuous_const) hψ.1.continuous hψ.2)
    (integrable_exp_mul hψ z)
  unfold testLaplace
  rw [key, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
  simp only
  ring

/-- `Λ_{ψ^{(k)}}(z) = (-z)^k Λ_ψ(z)`. -/
lemma testLaplace_iteratedDeriv {ψ : ℝ → ℝ} (hψ : IsTest ψ) (k : ℕ) (z : ℂ) :
    testLaplace (iteratedDeriv k ψ) z = (-z) ^ k * testLaplace ψ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, testLaplace_deriv (isTest_iteratedDeriv hψ k), ih]
    ring

/-- The basic bound `|Λ_ψ(z)| ≤ e^{B Re z} ∫ |ψ|` on `Re z ≥ 0`. -/
lemma norm_testLaplace_le {ψ : ℝ → ℝ} (hψ : IsTest ψ) {B : ℝ} (hB : tsupport ψ ⊆ Iic B)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖testLaplace ψ z‖ ≤ Real.exp (z.re * B) * ∫ v : ℝ, |ψ v| := by
  have hint : Integrable (fun v : ℝ => |ψ v|) volume :=
    (continuous_abs.comp hψ.1.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hψ.2 (fun v hv => by simp [hv]))
  unfold testLaplace
  calc ‖∫ v : ℝ, Complex.exp (z * (v : ℂ)) * (ψ v : ℂ)‖
      ≤ ∫ v : ℝ, ‖Complex.exp (z * (v : ℂ)) * (ψ v : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ, Real.exp (z.re * B) * |ψ v| := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun v => norm_nonneg _))
          (hint.const_mul _) (Eventually.of_forall (fun v => ?_))
        simp only
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        by_cases hv : ψ v = 0
        · simp [hv]
        · have hvB : v ≤ B := hB (subset_tsupport _ hv)
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_left hvB hz
    _ = Real.exp (z.re * B) * ∫ v : ℝ, |ψ v| := integral_const_mul _ _

lemma one_add_pow_le (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + a ^ k) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha k])
  · calc (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + a ^ k) := by gcongr; linarith

/-- The decay bound with a nonnegative constant. -/
lemma decay {φ : ℝ → ℝ} (hφ : IsTest φ) {B : ℝ} (hB : tsupport φ ⊆ Iic B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re →
      ‖testLaplace φ z‖ ≤ C * Real.exp (z.re * B) / (1 + ‖z‖) ^ k := by
  set I₀ : ℝ := ∫ v : ℝ, |φ v|
  set Iₖ : ℝ := ∫ v : ℝ, |iteratedDeriv k φ v|
  have hI₀ : 0 ≤ I₀ := integral_nonneg (fun v => abs_nonneg _)
  have hIₖ : 0 ≤ Iₖ := integral_nonneg (fun v => abs_nonneg _)
  refine ⟨2 ^ k * (I₀ + Iₖ), by positivity, fun z hz => ?_⟩
  have h0 := norm_testLaplace_le hφ hB hz
  have hk := norm_testLaplace_le (isTest_iteratedDeriv hφ k)
    ((tsupport_iteratedDeriv_subset φ k).trans hB) hz
  rw [testLaplace_iteratedDeriv hφ k z, norm_mul, norm_pow, norm_neg] at hk
  have hpos : 0 < (1 + ‖z‖) ^ k := by positivity
  rw [le_div_iff₀ hpos]
  have key := one_add_pow_le ‖z‖ (norm_nonneg z) k
  set L : ℝ := ‖testLaplace φ z‖
  set E : ℝ := Real.exp (z.re * B)
  calc L * (1 + ‖z‖) ^ k ≤ L * (2 ^ k * (1 + ‖z‖ ^ k)) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = 2 ^ k * (L + ‖z‖ ^ k * L) := by ring
    _ ≤ 2 ^ k * (E * I₀ + E * Iₖ) := by gcongr
    _ = 2 ^ k * (I₀ + Iₖ) * E := by ring

lemma exists_tsupport_Iic {ψ : ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ tsupport ψ ⊆ Iic B := by
  obtain ⟨B, hB⟩ := hψ.isCompact.bddAbove
  exact ⟨max B 0, le_max_right _ _, fun x hx => le_trans (hB hx) (le_max_left _ _)⟩

lemma polyGrowth_const_nonneg {F : ℂ → ℂ} {η C : ℝ} {N : ℕ}
    (h : ∀ z : ℂ, η ≤ z.re → ‖F z‖ ≤ C * (1 + ‖z‖) ^ N) : 0 ≤ C := by
  have h1 := h (η : ℂ) (by simp)
  have h2 : 0 < (1 + ‖(η : ℂ)‖) ^ N := by positivity
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) h2

end LaplacePair

open LaplacePair

theorem testLaplaceDecay : TestLaplaceDecay := by
  intro φ hφ B hB k
  obtain ⟨C, -, hC⟩ := decay hφ hB k
  exact ⟨C, hC⟩

theorem testLaplaceEntire : TestLaplaceEntire := by
  intro φ hφ z₀
  have hc : Continuous φ := hφ.1.continuous
  set R : ℝ := ‖z₀‖ + 1
  have hbound_int : Integrable (fun v : ℝ => Real.exp (R * |v|) * |v| * |φ v|) volume := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hasCompactSupport_of_vanish hφ.2 (fun v hv => by simp [hv])
  have hF'c : Continuous (fun v : ℝ => Complex.exp (z₀ * (v : ℂ)) * (v : ℂ) * (φ v : ℂ)) := by
    fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (v : ℝ) => Complex.exp (z * (v : ℂ)) * (φ v : ℂ))
    (F' := fun (z : ℂ) (v : ℝ) => Complex.exp (z * (v : ℂ)) * (v : ℂ) * (φ v : ℂ))
    (x₀ := z₀) (s := Metric.ball z₀ 1)
    (bound := fun v : ℝ => Real.exp (R * |v|) * |v| * |φ v|)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall (fun z => (integrable_exp_mul hφ z).aestronglyMeasurable))
    (integrable_exp_mul hφ z₀) hF'c.aestronglyMeasurable
    (ae_of_all _ (fun v z hz => ?_)) hbound_int (ae_of_all _ (fun v z _ => ?_))
  · exact key.2.differentiableAt
  · have hz' : ‖z‖ ≤ R := by
      have h1 : dist z z₀ < 1 := hz
      have h2 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at h1
      linarith
    have hre : (z * (v : ℂ)).re ≤ R * |v| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc z.re * v ≤ |z.re * v| := le_abs_self _
        _ = |z.re| * |v| := abs_mul _ _
        _ ≤ ‖z‖ * |v| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _)
        _ ≤ R * |v| := mul_le_mul_of_nonneg_right hz' (abs_nonneg _)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  · have h1 : HasDerivAt (fun z : ℂ => z * (v : ℂ)) (v : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (v : ℂ)
    exact h1.cexp.mul_const (φ v : ℂ)

/-- The integrand of the pairing is continuous on every line `Re z = η > 0`. -/
lemma LaplacePair.continuous_integrand {F : ℂ → ℂ} (hF : LaplaceAdmissible F) {φ : ℝ → ℝ}
    (hφ : IsTest φ) {η : ℝ} (hη : 0 < η) :
    Continuous (fun t : ℝ => F ((η : ℂ) + (t : ℂ) * I) *
      testLaplace φ ((η : ℂ) + (t : ℂ) * I)) := by
  have hl : Continuous (fun t : ℝ => (η : ℂ) + (t : ℂ) * I) := by fun_prop
  have hFc : Continuous (fun t : ℝ => F ((η : ℂ) + (t : ℂ) * I)) :=
    hF.1.continuousOn.comp_continuous hl (fun t => by simp [hη])
  exact hFc.mul ((testLaplaceEntire φ hφ).continuous.comp hl)

/-- On a vertical strip `a ≤ Re z ≤ b` with `a > 0`, the integrand of the pairing is
`O(1/(1 + (Im z)^2))`. -/
lemma LaplacePair.integrand_bound {F : ℂ → ℂ} (hF : LaplaceAdmissible F) {φ : ℝ → ℝ}
    (hφ : IsTest φ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖F z * testLaplace φ z‖ ≤ K / (1 + z.im ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := exists_tsupport_Iic hφ.2
  obtain ⟨C, N, hC⟩ := hF.2 a ha
  have hC0 : 0 ≤ C := polyGrowth_const_nonneg hC
  obtain ⟨D, hD0, hD⟩ := decay hφ hB (N + 2)
  refine ⟨C * D * Real.exp (b * B), by positivity, fun z hza hzb => ?_⟩
  have hre : 0 ≤ z.re := ha.le.trans hza
  have h1 := hC z hza
  have h2 := hD z hre
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have hexp : Real.exp (z.re * B) ≤ Real.exp (b * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzb hB0)
  have him : 1 + z.im ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    have h3 := Complex.abs_im_le_norm z
    have h4 : z.im ^ 2 = |z.im| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg z.im, norm_nonneg z]
  rw [norm_mul]
  calc ‖F z‖ * ‖testLaplace φ z‖
      ≤ (C * (1 + ‖z‖) ^ N) * (D * Real.exp (z.re * B) / (1 + ‖z‖) ^ (N + 2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C * D * Real.exp (z.re * B) / (1 + ‖z‖) ^ 2 := by
        field_simp
        ring
    _ ≤ C * D * Real.exp (b * B) / (1 + z.im ^ 2) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) him

theorem lapPairIntegrable : LapPairIntegrable := by
  intro F hF φ hφ η hη
  obtain ⟨K, -, hK⟩ := LaplacePair.integrand_bound hF hφ hη η
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
    (LaplacePair.continuous_integrand hF hφ hη).aestronglyMeasurable (ae_of_all _ (fun t => ?_))
  have := hK ((η : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  simpa [div_eq_mul_inv] using this

theorem lapPairContourIndep : LapPairContourIndep := by
  intro F hF φ hφ η η' hη hη'
  set G : ℂ → ℂ := fun z : ℂ => F z * testLaplace φ z with hG
  have hm : 0 < η ⊓ η' := lt_inf_iff.mpr ⟨hη, hη'⟩
  -- Cauchy's theorem on the rectangle `[η, η'] × [-T, T]`
  have hrect : ∀ T : ℝ,
      (∫ x : ℝ in η..η', G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in η..η', G ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y : ℝ in (-T)..T, G ((η' : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-T)..T, G ((η : ℂ) + (y : ℂ) * I)) = 0 := by
    intro T
    refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨η, -T⟩ ⟨η', T⟩ ?_
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hzre : 0 < z.re := lt_of_lt_of_le hm hz.1.1
    have hFz : DifferentiableAt ℂ F z :=
      hF.1.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzre)
    exact (hFz.mul (testLaplaceEntire φ hφ z)).differentiableWithinAt
  -- the horizontal sides tend to zero
  obtain ⟨K, -, hK⟩ := LaplacePair.integrand_bound hF hφ hm (η ⊔ η')
  have hH : ∀ s : ℝ, ‖∫ x : ℝ in η..η', G ((x : ℂ) + (s : ℂ) * I)‖ ≤
      K / (1 + s ^ 2) * |η' - η| := by
    intro s
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ uIcc η η' := uIoc_subset_uIcc hx
    have := hK ((x : ℂ) + (s : ℂ) * I) (by simpa using hx'.1) (by simpa using hx'.2)
    simpa [hG] using this
  have hlim0 : Tendsto (fun T : ℝ => K / (1 + T ^ 2) * |η' - η|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun T : ℝ => K / (1 + T ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using h2.mul_const |η' - η|
  have hHtop : Tendsto (fun T : ℝ => ∫ x : ℝ in η..η', G ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => hH T) hlim0
  have hHbot : Tendsto (fun T : ℝ => ∫ x : ℝ in η..η', G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hlim0
    have := hH (-T)
    rwa [neg_sq] at this
  -- the vertical sides tend to the integrals over the whole lines
  have hV : ∀ s : ℝ, 0 < s → Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, G ((s : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, G ((s : ℂ) + (y : ℂ) * I))) := fun s hs =>
    intervalIntegral_tendsto_integral (lapPairIntegrable F hF φ hφ s hs) tendsto_neg_atTop_atBot
      tendsto_id
  have hlim := ((hHbot.sub hHtop).add ((hV η' hη').const_smul I)).sub ((hV η hη).const_smul I)
  have h0 : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in η..η', G ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in η..η', G ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y : ℝ in (-T)..T, G ((η' : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-T)..T, G ((η : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    simp_rw [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim h0
  simp only [sub_self, zero_add, smul_eq_mul] at heq
  have heq' : (∫ y : ℝ, G ((η : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, G ((η' : ℂ) + (y : ℂ) * I) := by
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have := mul_left_cancel₀ hI (sub_eq_zero.mp heq)
    exact this.symm
  unfold lapPair
  rw [show (fun t : ℝ => F ((η : ℂ) + (t : ℂ) * I) * testLaplace φ ((η : ℂ) + (t : ℂ) * I)) =
    fun t : ℝ => G ((η : ℂ) + (t : ℂ) * I) from rfl, heq']

end

end LocalSigns
