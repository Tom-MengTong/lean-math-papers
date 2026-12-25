import LocalSigns.Interfaces4a
set_option autoImplicit false

/-!
# Deterministic estimates for Laplace pairings

The key steps are the local bounds from positivity and the obstruction
to an L² representative at the origin. These are used in Section 6.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace PairingTools

/-! ### Contour shifts and the continuous primitive -/

/-- Contour shift between two vertical lines: `H` holomorphic on a neighbourhood of the closed
strip `a ≤ Re z ≤ b` and `O(1/(1 + (Im z)^2))` there. -/
lemma integral_vertical_eq {H : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ H z)
    {K : ℝ} (hK : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖H z‖ ≤ K / (1 + z.im ^ 2)) :
    ∫ t : ℝ, H ((a : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, H ((b : ℂ) + (t : ℂ) * I) := by
  have hrect : ∀ T : ℝ,
      (∫ x : ℝ in a..b, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in a..b, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y : ℝ in (-T)..T, H ((b : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-T)..T, H ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    intro T
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ⟨a, -T⟩ ⟨b, T⟩ ?_
    · simpa using this
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have h1 : z.re ∈ uIcc a b := hz.1
    rw [uIcc_of_le hab] at h1
    exact (hd z h1.1 h1.2).differentiableWithinAt
  -- integrability on the vertical lines
  have hline : ∀ s : ℝ, a ≤ s → s ≤ b →
      Integrable (fun t : ℝ => H ((s : ℂ) + (t : ℂ) * I)) volume := by
    intro s hs1 hs2
    have hc : Continuous (fun t : ℝ => H ((s : ℂ) + (t : ℂ) * I)) := by
      refine continuous_iff_continuousAt.2 (fun t => ?_)
      have hl : Continuous (fun t : ℝ => (s : ℂ) + (t : ℂ) * I) := by fun_prop
      exact ((hd _ (by simpa using hs1) (by simpa using hs2)).continuousAt).comp hl.continuousAt
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hc.aestronglyMeasurable
      (ae_of_all _ (fun t => ?_))
    have := hK ((s : ℂ) + (t : ℂ) * I) (by simpa using hs1) (by simpa using hs2)
    simpa [div_eq_mul_inv] using this
  have hH : ∀ s : ℝ, ‖∫ x : ℝ in a..b, H ((x : ℂ) + (s : ℂ) * I)‖ ≤
      K / (1 + s ^ 2) * |b - a| := by
    intro s
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
    rw [uIcc_of_le hab] at hx'
    have := hK ((x : ℂ) + (s : ℂ) * I) (by simpa using hx'.1) (by simpa using hx'.2)
    simpa using this
  have hlim0 : Tendsto (fun T : ℝ => K / (1 + T ^ 2) * |b - a|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun T : ℝ => K / (1 + T ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using h2.mul_const |b - a|
  have hHtop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, H ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => hH T) hlim0
  have hHbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hlim0
    have := hH (-T)
    rwa [neg_sq] at this
  have hV : ∀ s : ℝ, a ≤ s → s ≤ b →
      Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, H ((s : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, H ((s : ℂ) + (y : ℂ) * I))) := fun s hs1 hs2 =>
    intervalIntegral_tendsto_integral (hline s hs1 hs2) tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hHbot.sub hHtop).add ((hV b hab le_rfl).const_smul I)).sub
    ((hV a le_rfl hab).const_smul I)
  have h0 : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in a..b, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in a..b, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y : ℝ in (-T)..T, H ((b : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-T)..T, H ((a : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    simp_rw [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim h0
  simp only [sub_self, zero_add, smul_eq_mul] at heq
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  exact (mul_left_cancel₀ hI (sub_eq_zero.mp heq)).symm

open LaplacePair

/-- On `Re z ≥ 0`, `|1 + z| ≥ (1 + |z|)/2`. -/
lemma half_one_add_norm_le {z : ℂ} (hz : 0 ≤ z.re) : (1 + ‖z‖) / 2 ≤ ‖1 + z‖ := by
  have h1 : 1 ≤ ‖1 + z‖ := by
    have := Complex.abs_re_le_norm (1 + z)
    have h2 : (1 + z).re = 1 + z.re := by simp
    rw [h2, abs_of_nonneg (by linarith)] at this
    linarith
  have h2 : ‖z‖ ≤ ‖1 + z‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖1 + z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  linarith

lemma one_div_one_add_norm_sq_le (z : ℂ) : 1 / (1 + ‖z‖) ^ 2 ≤ 1 / (1 + z.im ^ 2) := by
  apply one_div_le_one_div_of_le (by positivity)
  have h3 := Complex.abs_im_le_norm z
  nlinarith [abs_nonneg z.im, norm_nonneg z, sq_abs z.im]

/-- `F/(1+z)^{N+2}` is `O((1 + |z|)^{-2})` on `Re z ≥ η` when `F` is `O((1 + |z|)^N)` there. -/
lemma div_pow_bound {F : ℂ → ℂ} {η C : ℝ} {N : ℕ} (hη : 0 < η)
    (hC : ∀ z : ℂ, η ≤ z.re → ‖F z‖ ≤ C * (1 + ‖z‖) ^ N) {z : ℂ} (hz : η ≤ z.re) :
    ‖F z / (1 + z) ^ (N + 2)‖ ≤ C * 2 ^ (N + 2) / (1 + ‖z‖) ^ 2 := by
  have hz0 : 0 ≤ z.re := hη.le.trans hz
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have hle := half_one_add_norm_le hz0
  have hpos2 : 0 < ‖1 + z‖ := lt_of_lt_of_le (by positivity) hle
  have hC0 : 0 ≤ C := polyGrowth_const_nonneg hC
  rw [norm_div, norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : ((1 + ‖z‖) / 2) ^ (N + 2) ≤ ‖1 + z‖ ^ (N + 2) := pow_le_pow_left₀ (by positivity) hle _
  calc ‖F z‖ * (1 + ‖z‖) ^ 2 ≤ C * (1 + ‖z‖) ^ N * (1 + ‖z‖) ^ 2 := by
        gcongr; exact hC z hz
    _ = C * 2 ^ (N + 2) * ((1 + ‖z‖) / 2) ^ (N + 2) := by
        rw [div_pow, pow_add]; field_simp; ring
    _ ≤ C * 2 ^ (N + 2) * ‖1 + z‖ ^ (N + 2) := by gcongr

/-- The data of the inverse integral: `G` holomorphic on `Re z > 0` and
`|G z| ≤ K (1 + |z|)^{-2}` on `Re z ≥ η`. -/
structure LineData (G : ℂ → ℂ) (η K : ℝ) : Prop where
  pos : 0 < η
  diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ G z
  K_nonneg : 0 ≤ K
  bound : ∀ z : ℂ, η ≤ z.re → ‖G z‖ ≤ K / (1 + ‖z‖) ^ 2

/-- The inverse integral `∫ G(σ+it) e^{(σ+it)v} dt` on the line `Re z = σ`. -/
def lineInv (G : ℂ → ℂ) (σ v : ℝ) : ℂ :=
  ∫ t : ℝ, G ((σ : ℂ) + (t : ℂ) * I) * Complex.exp (((σ : ℂ) + (t : ℂ) * I) * (v : ℂ))

namespace LineData

variable {G : ℂ → ℂ} {η K : ℝ}

lemma cont_line (hG : LineData G η K) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * I)) := by
  refine continuous_iff_continuousAt.2 (fun t => ?_)
  have hl : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) := by fun_prop
  exact ((hG.diff _ (by simpa using hσ)).continuousAt).comp hl.continuousAt

lemma bound_im (hG : LineData G η K) {z : ℂ} (hz : η ≤ z.re) :
    ‖G z‖ ≤ K * (1 + z.im ^ 2)⁻¹ := by
  have h1 := hG.bound z hz
  have h2 := one_div_one_add_norm_sq_le z
  calc ‖G z‖ ≤ K / (1 + ‖z‖) ^ 2 := h1
    _ = K * (1 / (1 + ‖z‖) ^ 2) := by ring
    _ ≤ K * (1 / (1 + z.im ^ 2)) := by gcongr; exact hG.K_nonneg
    _ = K * (1 + z.im ^ 2)⁻¹ := by rw [one_div]

lemma bound_line (hG : LineData G η K) {σ : ℝ} (hσ : η ≤ σ) (t : ℝ) :
    ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K * (1 + t ^ 2)⁻¹ := by
  have := hG.bound_im (z := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  simpa using this

lemma integrable_line (hG : LineData G η K) {σ : ℝ} (hσ : η ≤ σ) :
    Integrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * I)) volume :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
    (hG.cont_line (hG.pos.trans_le hσ)).aestronglyMeasurable
    (ae_of_all _ (fun t => hG.bound_line hσ t))

lemma lineInv_indep (hG : LineData G η K) {σ σ' : ℝ} (hσ : η ≤ σ) (hσσ' : σ ≤ σ') (v : ℝ) :
    lineInv G σ v = lineInv G σ' v := by
  unfold lineInv
  refine integral_vertical_eq (H := fun w : ℂ => G w * Complex.exp (w * (v : ℂ))) hσσ' ?_
    (K := K * Real.exp (σ' * |v|)) ?_
  · intro z h1 _
    have : 0 < z.re := by linarith [hG.pos]
    exact (hG.diff z this).mul (by fun_prop)
  · intro z h1 h2
    have hzre : 0 < z.re := by linarith [hG.pos]
    rw [norm_mul, Complex.norm_exp]
    have hre : (z * (v : ℂ)).re = z.re * v := by simp
    rw [hre]
    have he : Real.exp (z.re * v) ≤ Real.exp (σ' * |v|) := by
      apply Real.exp_le_exp.2
      calc z.re * v ≤ |z.re * v| := le_abs_self _
        _ = z.re * |v| := by rw [abs_mul, abs_of_pos hzre]
        _ ≤ σ' * |v| := by gcongr
    have hG' := hG.bound_im (z := z) (by linarith)
    have hK0 := hG.K_nonneg
    calc ‖G z‖ * Real.exp (z.re * v) ≤ (K * (1 + z.im ^ 2)⁻¹) * Real.exp (σ' * |v|) := by
          gcongr
      _ = K * Real.exp (σ' * |v|) / (1 + z.im ^ 2) := by ring

lemma norm_integrand_le (hG : LineData G η K) {σ : ℝ} (hσ : η ≤ σ) (v t : ℝ) :
    ‖G ((σ : ℂ) + (t : ℂ) * I) * Complex.exp (((σ : ℂ) + (t : ℂ) * I) * (v : ℂ))‖ ≤
      K * Real.exp (σ * v) * (1 + t ^ 2)⁻¹ := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (((σ : ℂ) + (t : ℂ) * I) * (v : ℂ)).re = σ * v := by simp
  rw [hre]
  have := hG.bound_line hσ t
  calc ‖G ((σ : ℂ) + (t : ℂ) * I)‖ * Real.exp (σ * v)
      ≤ K * (1 + t ^ 2)⁻¹ * Real.exp (σ * v) := by gcongr
    _ = K * Real.exp (σ * v) * (1 + t ^ 2)⁻¹ := by ring

lemma lineInv_bound (hG : LineData G η K) {σ : ℝ} (hσ : η ≤ σ) (v : ℝ) :
    ‖lineInv G σ v‖ ≤ K * π * Real.exp (σ * v) := by
  unfold lineInv
  calc ‖∫ t : ℝ, G ((σ : ℂ) + (t : ℂ) * I) * Complex.exp (((σ : ℂ) + (t : ℂ) * I) * (v : ℂ))‖
      ≤ ∫ t : ℝ, K * Real.exp (σ * v) * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
          (ae_of_all _ (fun t => hG.norm_integrand_le hσ v t))
    _ = K * π * Real.exp (σ * v) := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

lemma lineInv_eq_zero_of_neg (hG : LineData G η K) {v : ℝ} (hv : v < 0) :
    lineInv G η v = 0 := by
  have hT : Tendsto (fun σ : ℝ => K * π * Real.exp (σ * v)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ => σ * v) atTop atBot := tendsto_id.atTop_mul_const_of_neg hv
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (K * π)
  have h0 : ‖lineInv G η v‖ ≤ 0 := by
    refine ge_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop η] with σ hσ
    rw [hG.lineInv_indep le_rfl hσ v]
    exact hG.lineInv_bound hσ v
  exact norm_le_zero_iff.mp h0

lemma lineInv_continuous (hG : LineData G η K) : Continuous (lineInv G η) := by
  refine continuous_iff_continuousAt.2 (fun v₀ => ?_)
  unfold lineInv
  have hcl := hG.cont_line hG.pos
  refine continuousAt_of_dominated
    (bound := fun t : ℝ => K * Real.exp (η * (|v₀| + 1)) * (1 + t ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun v => ?_)
    exact (hcl.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds v₀ one_pos] with v hv
    refine ae_of_all _ (fun t => ?_)
    have h1 := hG.norm_integrand_le le_rfl v t
    have hv' : |v| ≤ |v₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hv
      have := abs_sub_abs_le_abs_sub v v₀
      linarith
    have h2 : Real.exp (η * v) ≤ Real.exp (η * (|v₀| + 1)) := by
      apply Real.exp_le_exp.2
      calc η * v ≤ η * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) hG.pos.le
        _ ≤ η * (|v₀| + 1) := mul_le_mul_of_nonneg_left hv' hG.pos.le
    calc _ ≤ K * Real.exp (η * v) * (1 + t ^ 2)⁻¹ := h1
      _ ≤ K * Real.exp (η * (|v₀| + 1)) * (1 + t ^ 2)⁻¹ := by
          gcongr; exact hG.K_nonneg
  · exact integrable_inv_one_add_sq.const_mul _
  · exact ae_of_all _ (fun t => by fun_prop)

lemma lineInv_eq_zero_of_nonpos (hG : LineData G η K) {v : ℝ} (hv : v ≤ 0) :
    lineInv G η v = 0 := by
  rcases hv.lt_or_eq with hv | hv
  · exact hG.lineInv_eq_zero_of_neg hv
  · subst hv
    have hc := (hG.lineInv_continuous).continuousAt (x := 0)
    have h1 : Tendsto (lineInv G η) (𝓝[<] 0) (𝓝 (lineInv G η 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds hc
    have h2 : Tendsto (lineInv G η) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : v < 0)
      exact (hG.lineInv_eq_zero_of_neg hv).symm
    exact tendsto_nhds_unique h1 h2

/-- The primitive `f(v) = (1/2π) ∫ G(η+it) e^{(η+it)v} dt`. -/
lemma prim_bound (hG : LineData G η K) (v : ℝ) :
    ‖(1 / (2 * π) : ℂ) * lineInv G η v‖ ≤ K / 2 * Real.exp (η * v) := by
  rw [norm_mul]
  have h1 := hG.lineInv_bound le_rfl v
  have h2 : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [h2]
  have hpi := Real.pi_pos
  calc 1 / (2 * π) * ‖lineInv G η v‖ ≤ 1 / (2 * π) * (K * π * Real.exp (η * v)) := by gcongr
    _ = K / 2 * Real.exp (η * v) := by field_simp

/-- `e^{-σv} f(v)` is integrable for `σ > η`. -/
lemma prim_integrable (hG : LineData G η K) {σ : ℝ} (hσ : η < σ) :
    Integrable (fun v : ℝ => ((Real.exp (-(σ * v)) : ℝ) : ℂ) *
      ((1 / (2 * π) : ℂ) * lineInv G η v)) volume := by
  have hb : Integrable ((Ioi (0 : ℝ)).indicator
      (fun v : ℝ => K / 2 * Real.exp ((η - σ) * v))) volume :=
    IntegrableOn.integrable_indicator
      ((integrableOn_exp_mul_Ioi (by linarith : η - σ < 0) 0).const_mul (K / 2)) measurableSet_Ioi
  refine Integrable.mono' hb ?_ (ae_of_all _ (fun v => ?_))
  · exact (by
      have := hG.lineInv_continuous
      fun_prop : Continuous (fun v : ℝ => ((Real.exp (-(σ * v)) : ℝ) : ℂ) *
        ((1 / (2 * π) : ℂ) * lineInv G η v))).aestronglyMeasurable
  · by_cases hv : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := hG.prim_bound v
      calc Real.exp (-(σ * v)) * ‖(1 / (2 * π) : ℂ) * lineInv G η v‖
          ≤ Real.exp (-(σ * v)) * (K / 2 * Real.exp (η * v)) := by gcongr
        _ = K / 2 * Real.exp ((η - σ) * v) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv),
        hG.lineInv_eq_zero_of_nonpos (not_lt.1 hv)]
      simp

open scoped FourierTransform in
/-- Fourier inversion: for `Re z > η`, `∫ e^{-zv} f(v) dv = G z`. -/
lemma laplace_prim (hG : LineData G η K) {z : ℂ} (hz : η < z.re) :
    ∫ v : ℝ, Complex.exp (-(z * (v : ℂ))) * ((1 / (2 * π) : ℂ) * lineInv G η v) = G z := by
  have hσ0 : 0 < z.re := hG.pos.trans hz
  have hpi : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t : ℝ => G ((z.re : ℂ) + ((2 * π * t : ℝ) : ℂ) * I) :=
    ⟨_, rfl⟩
  have hgc : Continuous g := by
    have h1 := hG.cont_line hσ0
    have h2 : Continuous (fun t : ℝ => 2 * π * t) := continuous_const.mul continuous_id
    rw [hg]
    exact h1.comp h2
  have hgi : Integrable g volume := by
    rw [hg]
    exact (hG.integrable_line hz.le).comp_mul_left' hpi.ne'
  have hinv : ∀ v : ℝ, 𝓕⁻ g v = ((Real.exp (-(z.re * v)) : ℝ) : ℂ) *
      ((1 / (2 * π) : ℂ) * lineInv G η v) := by
    intro v
    rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]
    obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun s : ℝ =>
        Complex.exp (((s * v : ℝ) : ℂ) * I) * G ((z.re : ℂ) + (s : ℂ) * I) := ⟨_, rfl⟩
    have h1 : (∫ t : ℝ, Complex.exp (((-2 * π * t * -v : ℝ) : ℂ) * I) • g t) =
        ∫ t : ℝ, h (2 * π * t) := by
      refine integral_congr_ae (ae_of_all _ (fun t => ?_))
      have e1 : (-2 * π * t * -v : ℝ) = 2 * π * t * v := by ring
      dsimp only
      rw [hg, hh, smul_eq_mul, e1]
    rw [h1, Measure.integral_comp_mul_left h (2 * π), abs_of_pos (inv_pos.2 hpi)]
    have h2 : lineInv G η v = ((Real.exp (z.re * v) : ℝ) : ℂ) * ∫ s : ℝ, h s := by
      rw [hG.lineInv_indep le_rfl hz.le v]
      unfold lineInv
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ (fun s => ?_))
      have e2 : ((z.re : ℂ) + (s : ℂ) * I) * (v : ℂ) =
          ((z.re * v : ℝ) : ℂ) + ((s * v : ℝ) : ℂ) * I := by push_cast; ring
      dsimp only
      rw [hh, e2, Complex.exp_add, ← Complex.ofReal_exp]
      ring
    have he : ((Real.exp (-(z.re * v)) : ℝ) : ℂ) * ((Real.exp (z.re * v) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    rw [h2, Complex.real_smul]
    calc (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, h s
        = 1 / (2 * (π : ℂ)) * (((Real.exp (-(z.re * v)) : ℝ) : ℂ) *
            ((Real.exp (z.re * v) : ℝ) : ℂ)) * ∫ s : ℝ, h s := by rw [he]; push_cast; ring
      _ = _ := by ring
  have hFg : Integrable (𝓕 g) volume := by
    have h1 : 𝓕 g = fun v : ℝ => 𝓕⁻ g (-v) := by
      ext v; rw [fourierInv_eq_fourier_neg, neg_neg]
    rw [h1]
    simp_rw [hinv]
    exact (hG.prim_integrable hz).comp_neg
  have key := hgi.fourier_fourierInv_eq hFg (hgc.continuousAt (x := z.im / (2 * π)))
  rw [fourier_real_eq_integral_exp_smul] at key
  have hgz : g (z.im / (2 * π)) = G z := by
    have e3 : (2 * π * (z.im / (2 * π)) : ℝ) = z.im := by field_simp
    rw [hg]
    simp only
    rw [e3, Complex.re_add_im]
  rw [← hgz, ← key]
  refine integral_congr_ae (ae_of_all _ (fun v => ?_))
  dsimp only
  rw [hinv, smul_eq_mul]
  have e4 : (((-2 * π * v * (z.im / (2 * π)) : ℝ) : ℂ) * I) + ((-(z.re * v) : ℝ) : ℂ) =
      -(z * (v : ℂ)) := by
    have hx : (-2 * π * v * (z.im / (2 * π)) : ℝ) = -(v * z.im) := by field_simp
    rw [hx]
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast; ring
  rw [Complex.ofReal_exp, ← e4, Complex.exp_add]
  ring

end LineData

/-! ### The weak-null argument and the tests of `ValueFromL2Rep` -/


/-- A real functional on a class `P` of functions, linear and bounded by the `L²` norm, tends to
`0` along a family `g r` that is bounded in `L²` and weakly null against `P`. (No Riesz
representation: if `|W (g r)| ≥ ε` frequently, adding `± g r` greedily for large `r` builds
`Φ_N ∈ P` with `W Φ_N ≥ N ε` and `‖Φ_N‖² ≤ N (B + 2)`.) -/
lemma weak_null {W : (ℝ → ℝ) → ℝ} {P : (ℝ → ℝ) → Prop} {M B : ℝ}
    (hP0 : P (fun _ : ℝ => 0))
    (hPadd : ∀ φ ψ : ℝ → ℝ, P φ → P ψ → ∀ s : ℝ, P (fun v : ℝ => φ v + s * ψ v))
    (hlin : ∀ φ ψ : ℝ → ℝ, P φ → P ψ → ∀ s : ℝ,
      W (fun v : ℝ => φ v + s * ψ v) = W φ + s * W ψ)
    (hbd : ∀ φ : ℝ → ℝ, P φ → |W φ| ≤ M * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ)))
    (hsq : ∀ φ ψ : ℝ → ℝ, P φ → P ψ → ∀ s : ℝ,
      ∫ v : ℝ, (φ v + s * ψ v) ^ (2 : ℕ) =
        (∫ v : ℝ, φ v ^ (2 : ℕ)) + 2 * s * (∫ v : ℝ, φ v * ψ v) + s ^ 2 * ∫ v : ℝ, ψ v ^ (2 : ℕ))
    (g : ℝ → ℝ → ℝ) (hg : ∀ᶠ r : ℝ in atTop, P (g r))
    (hB : ∀ᶠ r : ℝ in atTop, ∫ v : ℝ, g r v ^ (2 : ℕ) ≤ B)
    (hweak : ∀ φ : ℝ → ℝ, P φ → Tendsto (fun r : ℝ => ∫ v : ℝ, φ v * g r v) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => W (g r)) atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ r : ℝ in atTop, ε ≤ |W (g r)| := by
    rw [Metric.tendsto_nhds] at hcon
    push Not at hcon
    obtain ⟨ε, hε, h⟩ := hcon
    refine ⟨ε, hε, h.mono (fun r hr => ?_)⟩
    simpa [Real.dist_eq] using hr
  have hW0 : W (fun _ : ℝ => 0) = 0 := by
    have h := hlin _ _ hP0 hP0 1
    simp only [mul_zero, add_zero, one_mul] at h
    linarith
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hbd' : ∀ φ : ℝ → ℝ, P φ → |W φ| ≤ M' * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ)) := by
    intro φ hφ
    exact (hbd φ hφ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have key : ∀ N : ℕ, ∃ Φ : ℝ → ℝ, P Φ ∧ (N : ℝ) * ε ≤ W Φ ∧
      ∫ v : ℝ, Φ v ^ (2 : ℕ) ≤ N * (B' + 2) := by
    intro N
    induction N with
    | zero => exact ⟨fun _ : ℝ => 0, hP0, by simp [hW0], by simp⟩
    | succ N ih =>
      obtain ⟨Φ, hΦP, hΦW, hΦsq⟩ := ih
      have hev : ∀ᶠ r : ℝ in atTop, P (g r) ∧ (∫ v : ℝ, g r v ^ (2 : ℕ)) ≤ B ∧
          |∫ v : ℝ, Φ v * g r v| ≤ 1 := by
        have h3 := (hweak Φ hΦP).eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
        filter_upwards [hg, hB, h3] with r h1 h2 h3
        refine ⟨h1, h2, ?_⟩
        simpa [Metric.mem_closedBall, Real.dist_eq] using h3
      obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr4⟩ := (hev.and_frequently hfreq).exists
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = if 0 ≤ W (g r) then 1 else -1 := ⟨_, rfl⟩
      have hs2 : s ^ 2 = 1 := by rw [hs]; split_ifs <;> norm_num
      have hsW : s * W (g r) = |W (g r)| := by
        rw [hs]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [abs_of_neg (not_le.1 h)]; ring
      have hsI : s * (∫ v : ℝ, Φ v * g r v) ≤ 1 := by
        have h1 : |s| = 1 := by rw [hs]; split_ifs <;> norm_num
        calc s * (∫ v : ℝ, Φ v * g r v) ≤ |s * (∫ v : ℝ, Φ v * g r v)| := le_abs_self _
          _ = |∫ v : ℝ, Φ v * g r v| := by rw [abs_mul, h1, one_mul]
          _ ≤ 1 := hr3
      refine ⟨fun v : ℝ => Φ v + s * g r v, hPadd _ _ hΦP hr1 s, ?_, ?_⟩
      · rw [hlin _ _ hΦP hr1 s, hsW]
        push_cast
        linarith
      · rw [hsq _ _ hΦP hr1 s, hs2]
        have hr2' : (∫ v : ℝ, g r v ^ (2 : ℕ)) ≤ B' := hr2.trans (le_max_left _ _)
        push_cast
        nlinarith
  -- the contradiction
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M' ^ 2 * (B' + 2) / ε ^ 2 < N := exists_nat_gt _
  obtain ⟨Φ, hΦP, hΦW, hΦsq⟩ := key N
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have h1 : (N : ℝ) * ε ≤ M' * Real.sqrt (N * (B' + 2)) := by
    calc (N : ℝ) * ε ≤ W Φ := hΦW
      _ ≤ |W Φ| := le_abs_self _
      _ ≤ M' * Real.sqrt (∫ v : ℝ, Φ v ^ (2 : ℕ)) := hbd' Φ hΦP
      _ ≤ M' * Real.sqrt (N * (B' + 2)) := by gcongr
  have h2 : ((N : ℝ) * ε) ^ 2 ≤ M' ^ 2 * (N * (B' + 2)) := by
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_pow] at h3
  have h4 : (N : ℝ) * ε ^ 2 ≤ M' ^ 2 * (B' + 2) := by
    have h5 : (N : ℝ) * ((N : ℝ) * ε ^ 2) ≤ (N : ℝ) * (M' ^ 2 * (B' + 2)) := by nlinarith
    exact le_of_mul_le_mul_left h5 hN0
  have h6 : M' ^ 2 * (B' + 2) < (N : ℝ) * ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  linarith

/-- The left cutoff: `θ(x) = 0` for `x ≤ -1`, `θ(x) = 1` for `x ≥ -1/2`. -/
def leftCut (x : ℝ) : ℝ := Real.smoothTransition (2 * x + 2)

lemma contDiff_leftCut : ContDiff ℝ ∞ leftCut := by
  unfold leftCut
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma leftCut_eq_zero {x : ℝ} (hx : x ≤ -1) : leftCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma leftCut_eq_one {x : ℝ} (hx : -1 / 2 ≤ x) : leftCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma leftCut_nonneg (x : ℝ) : 0 ≤ leftCut x := Real.smoothTransition.nonneg _

lemma leftCut_le_one (x : ℝ) : leftCut x ≤ 1 := Real.smoothTransition.le_one _

/-- The test `√r e^{-rv} χ(v) θ(rv)` of `ValueFromL2Rep`. -/
def valTest (χ : ℝ → ℝ) (r v : ℝ) : ℝ :=
  Real.sqrt r * Real.exp ((-r) * v) * χ v * leftCut (r * v)

section valTest

variable {χ : ℝ → ℝ}

lemma isTest_valTest (hχc : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) (r : ℝ) :
    IsTest (valTest χ r) := by
  refine ⟨?_, ?_⟩
  · unfold valTest
    have h1 : ContDiff ℝ ∞ (fun v : ℝ => Real.exp ((-r) * v)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ (fun v : ℝ => leftCut (r * v)) :=
      contDiff_leftCut.comp (contDiff_const.mul contDiff_id)
    exact ((contDiff_const.mul h1).mul hχc).mul h2
  · exact LaplacePair.hasCompactSupport_of_vanish hχs (fun v hv => by simp [valTest, hv])

lemma tsupport_valTest_subset (r : ℝ) : tsupport (valTest χ r) ⊆ tsupport χ := by
  refine closure_mono (fun v hv => ?_)
  intro h0
  apply hv
  simp [valTest, h0]

lemma valTest_eq_zero_of_le {r v : ℝ} (hr : 0 < r) (hv : v ≤ -1 / r) : valTest χ r v = 0 := by
  have h : r * v ≤ -1 := by
    rw [le_div_iff₀ hr] at hv; linarith
  simp [valTest, leftCut_eq_zero h]

lemma abs_valTest_le (hχ0 : ∀ v : ℝ, 0 ≤ χ v) (hχ1 : ∀ v : ℝ, χ v ≤ 1) {r : ℝ} (hr : 0 < r)
    (v : ℝ) : |valTest χ r v| ≤
      (Ioi (-1 / r)).indicator (fun v : ℝ => Real.sqrt r * Real.exp ((-r) * v)) v := by
  by_cases hv : v ∈ Ioi (-1 / r)
  · rw [indicator_of_mem hv]
    unfold valTest
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (hχ0 v), abs_of_nonneg (leftCut_nonneg _)]
    have h1 := hχ1 v
    have h2 := leftCut_le_one (r * v)
    have h3 := hχ0 v
    have h4 := leftCut_nonneg (r * v)
    have h5 : 0 ≤ Real.sqrt r * Real.exp ((-r) * v) := by positivity
    calc Real.sqrt r * Real.exp ((-r) * v) * χ v * leftCut (r * v)
        ≤ Real.sqrt r * Real.exp ((-r) * v) * 1 * 1 := by gcongr
      _ = Real.sqrt r * Real.exp ((-r) * v) := by ring
  · rw [indicator_of_notMem hv, valTest_eq_zero_of_le hr (not_lt.1 hv), abs_zero]

lemma integrable_of_isTest {φ : ℝ → ℝ} (hφ : IsTest φ) : Integrable φ volume :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2

lemma integrable_mul_of_isTest {φ ψ : ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    Integrable (fun v : ℝ => φ v * ψ v) volume :=
  (hφ.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_right

lemma integrable_sq_of_isTest {φ : ℝ → ℝ} (hφ : IsTest φ) :
    Integrable (fun v : ℝ => φ v ^ (2 : ℕ)) volume := by
  have := integrable_mul_of_isTest hφ hφ
  simpa [sq] using this

lemma integral_sq_valTest_le (hχc : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (hχ0 : ∀ v : ℝ, 0 ≤ χ v) (hχ1 : ∀ v : ℝ, χ v ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∫ v : ℝ, valTest χ r v ^ (2 : ℕ) ≤ Real.exp 2 / 2 := by
  have hb : ∀ v : ℝ, valTest χ r v ^ (2 : ℕ) ≤
      (Ioi (-1 / r)).indicator (fun v : ℝ => r * Real.exp ((-2 * r) * v)) v := by
    intro v
    have h := abs_valTest_le hχ0 hχ1 hr v
    by_cases hv : v ∈ Ioi (-1 / r)
    · rw [indicator_of_mem hv] at h ⊢
      rw [← sq_abs]
      calc |valTest χ r v| ^ 2 ≤ (Real.sqrt r * Real.exp ((-r) * v)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = r * Real.exp ((-2 * r) * v) := by
            rw [mul_pow, Real.sq_sqrt hr.le, sq, ← Real.exp_add]; congr 2; ring
    · rw [indicator_of_notMem hv] at h ⊢
      have h0 : valTest χ r v = 0 := abs_nonpos_iff.1 h
      rw [h0]; norm_num
  have hint : Integrable ((Ioi (-1 / r)).indicator
      (fun v : ℝ => r * Real.exp ((-2 * r) * v))) volume :=
    IntegrableOn.integrable_indicator
      ((integrableOn_exp_mul_Ioi (by linarith : -2 * r < 0) _).const_mul r) measurableSet_Ioi
  calc ∫ v : ℝ, valTest χ r v ^ (2 : ℕ)
      ≤ ∫ v : ℝ, (Ioi (-1 / r)).indicator (fun v : ℝ => r * Real.exp ((-2 * r) * v)) v :=
        integral_mono (integrable_sq_of_isTest (isTest_valTest hχc hχs r)) hint hb
    _ = ∫ v : ℝ in Ioi (-1 / r), r * Real.exp ((-2 * r) * v) := integral_indicator measurableSet_Ioi
    _ = Real.exp 2 / 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * r < 0)]
        have : (-2 * r) * (-1 / r) = 2 := by field_simp
        rw [this]
        field_simp

lemma integral_abs_valTest_le (hχc : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (hχ0 : ∀ v : ℝ, 0 ≤ χ v) (hχ1 : ∀ v : ℝ, χ v ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∫ v : ℝ, |valTest χ r v| ≤ Real.exp 1 / Real.sqrt r := by
  have hint : Integrable ((Ioi (-1 / r)).indicator
      (fun v : ℝ => Real.sqrt r * Real.exp ((-r) * v))) volume :=
    IntegrableOn.integrable_indicator
      ((integrableOn_exp_mul_Ioi (by linarith : -r < 0) _).const_mul _) measurableSet_Ioi
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  calc ∫ v : ℝ, |valTest χ r v|
      ≤ ∫ v : ℝ, (Ioi (-1 / r)).indicator (fun v : ℝ => Real.sqrt r * Real.exp ((-r) * v)) v :=
        integral_mono (integrable_of_isTest (isTest_valTest hχc hχs r)).abs hint
          (abs_valTest_le hχ0 hχ1 hr)
    _ = ∫ v : ℝ in Ioi (-1 / r), Real.sqrt r * Real.exp ((-r) * v) :=
        integral_indicator measurableSet_Ioi
    _ = Real.exp 1 / Real.sqrt r := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -r < 0)]
        have : (-r) * (-1 / r) = 1 := by field_simp
        rw [this]
        have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
        field_simp
        nlinarith [h2]

lemma valTest_eventuallyEq_exp {a : ℝ} (hχe : ∀ v : ℝ, |v| ≤ a → χ v = 1) {r v : ℝ}
    (hr : 0 < r) (hra : 1 / (2 * r) ≤ a) (hv : v ∈ Ioo (-1 / (2 * r)) a) :
    valTest χ r =ᶠ[𝓝 v] fun w : ℝ => Real.sqrt r * Real.exp ((-r) * w) := by
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
  have hw1 : -1 < w * (2 * r) := by
    have := hw.1; rwa [div_lt_iff₀ (by positivity)] at this
  have h1 : χ w = 1 := by
    refine hχe w (abs_le.2 ⟨?_, hw.2.le⟩)
    have : -(1 / (2 * r)) < w := by have := hw.1; rwa [neg_div] at this
    linarith
  have h2 : leftCut (r * w) = 1 := leftCut_eq_one (by nlinarith)
  simp [valTest, h1, h2]

lemma valTest_eventuallyEq_exp_mul {r v : ℝ} (hr : 0 < r) (hv : -1 / (2 * r) < v) :
    valTest χ r =ᶠ[𝓝 v] fun w : ℝ => Real.sqrt r * (Real.exp ((-r) * w) * χ w) := by
  filter_upwards [Ioi_mem_nhds hv] with w hw
  have hw1 : -1 < w * (2 * r) := by
    have h := (show -1 / (2 * r) < w from hw); rwa [div_lt_iff₀ (by positivity)] at h
  have h2 : leftCut (r * w) = 1 := leftCut_eq_one (by nlinarith)
  simp only [valTest, h2, mul_one]
  ring

lemma iteratedDeriv_valTest_of_mem {a : ℝ} (hχe : ∀ v : ℝ, |v| ≤ a → χ v = 1) {r v : ℝ}
    (hr : 0 < r) (hra : 1 / (2 * r) ≤ a) (hv : v ∈ Ioo (-1 / (2 * r)) a) (i : ℕ) :
    iteratedDeriv i (valTest χ r) v = Real.sqrt r * ((-r) ^ i * Real.exp ((-r) * v)) := by
  rw [(valTest_eventuallyEq_exp hχe hr hra hv).iteratedDeriv_eq i]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]

lemma iteratedDeriv_valTest_eq_sum (hχc : ContDiff ℝ ∞ χ) {r v : ℝ} (hr : 0 < r)
    (hv : -1 / (2 * r) < v) (i : ℕ) :
    iteratedDeriv i (valTest χ r) v = Real.sqrt r * ∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * ((-r) ^ j * Real.exp ((-r) * v)) * iteratedDeriv (i - j) χ v := by
  rw [(valTest_eventuallyEq_exp_mul hr hv).iteratedDeriv_eq i, iteratedDeriv_const_mul_field]
  have h1 : ContDiffAt ℝ i (fun w : ℝ => Real.exp ((-r) * w)) v :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have h2 : ContDiffAt ℝ i χ v := (hχc.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul h1 h2]
  simp only [iteratedDeriv_exp_const_mul]

lemma one_add_pow_eq_sum (r : ℝ) (i : ℕ) :
    (1 + r) ^ i = ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * r ^ j := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [one_pow, mul_one, mul_comm]

lemma abs_iteratedDeriv_valTest_le (hχc : ContDiff ℝ ∞ χ) {n : ℕ} {K : ℝ}
    (hK : ∀ k : ℕ, k ≤ n → ∀ v : ℝ, |iteratedDeriv k χ v| ≤ K) {r v : ℝ} (hr : 0 < r)
    (hv : -1 / (2 * r) < v) {i : ℕ} (hi : i ≤ n) :
    |iteratedDeriv i (valTest χ r) v| ≤ Real.sqrt r * K * (1 + r) ^ n * Real.exp ((-r) * v) := by
  rw [iteratedDeriv_valTest_eq_sum hχc hr hv i]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have he := Real.exp_pos ((-r) * v)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : |∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * ((-r) ^ j * Real.exp ((-r) * v)) * iteratedDeriv (i - j) χ v| ≤
      K * Real.exp ((-r) * v) * (1 + r) ^ i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [one_add_pow_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hr, abs_of_pos he, Nat.abs_cast]
    have hj' : i - j ≤ n := by omega
    have := hK (i - j) hj' v
    calc (i.choose j : ℝ) * (r ^ j * Real.exp ((-r) * v)) * |iteratedDeriv (i - j) χ v|
        ≤ (i.choose j : ℝ) * (r ^ j * Real.exp ((-r) * v)) * K := by gcongr
      _ = K * Real.exp ((-r) * v) * ((i.choose j : ℝ) * r ^ j) := by ring
  have hpow : (1 + r) ^ i ≤ (1 + r) ^ n := pow_le_pow_right₀ (by linarith) hi
  calc Real.sqrt r * |∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ((-r) ^ j * Real.exp ((-r) * v)) * iteratedDeriv (i - j) χ v|
      ≤ Real.sqrt r * (K * Real.exp ((-r) * v) * (1 + r) ^ i) := by gcongr
    _ ≤ Real.sqrt r * (K * Real.exp ((-r) * v) * (1 + r) ^ n) := by gcongr
    _ = Real.sqrt r * K * (1 + r) ^ n * Real.exp ((-r) * v) := by ring

end valTest

/-- The operator `(1 - ∂)^n` of `PrimitiveRep`. -/
def Dop (n : ℕ) (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (-1) ^ i * iteratedDeriv i φ v

lemma Dop_valTest_of_mem {χ : ℝ → ℝ} {a : ℝ} (hχe : ∀ v : ℝ, |v| ≤ a → χ v = 1) {r v : ℝ}
    (hr : 0 < r) (hra : 1 / (2 * r) ≤ a) (hv : v ∈ Ioo (-1 / (2 * r)) a) (n : ℕ) :
    Dop n (valTest χ r) v = Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v) := by
  unfold Dop
  simp_rw [iteratedDeriv_valTest_of_mem hχe hr hra hv]
  rw [one_add_pow_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : (-1 : ℝ) ^ i * (-r) ^ i = r ^ i := by rw [← mul_pow]; ring
  linear_combination ((n.choose i : ℝ) * Real.sqrt r * Real.exp ((-r) * v)) * this

lemma abs_Dop_valTest_le {χ : ℝ → ℝ} (hχc : ContDiff ℝ ∞ χ) {n : ℕ} {K : ℝ}
    (hK : ∀ k : ℕ, k ≤ n → ∀ v : ℝ, |iteratedDeriv k χ v| ≤ K) {r v : ℝ} (hr : 0 < r)
    (hv : -1 / (2 * r) < v) :
    |Dop n (valTest χ r) v| ≤
      2 ^ n * (Real.sqrt r * K * (1 + r) ^ n * Real.exp ((-r) * v)) := by
  unfold Dop
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (-1) ^ i * iteratedDeriv i (valTest χ r) v|
      ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * (-1) ^ i * iteratedDeriv i (valTest χ r) v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (Real.sqrt r * K * (1 + r) ^ n * Real.exp ((-r) * v)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
        have hi' : i ≤ n := by simp at hi; omega
        gcongr
        exact abs_iteratedDeriv_valTest_le hχc hK hr hv hi'
    _ = 2 ^ n * (Real.sqrt r * K * (1 + r) ^ n * Real.exp ((-r) * v)) := by
        rw [← Finset.sum_mul, hsum]

/-- Bounds on finitely many derivatives of a test function. -/
lemma exists_bound_iteratedDeriv {φ : ℝ → ℝ} (hφ : IsTest φ) (n : ℕ) :
    ∃ K : ℝ, ∀ k : ℕ, k ≤ n → ∀ v : ℝ, |iteratedDeriv k φ v| ≤ K := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := (LaplacePair.isTest_iteratedDeriv hφ 0).1.continuous.bounded_above_of_compact_support
      (LaplacePair.isTest_iteratedDeriv hφ 0).2
    refine ⟨C, fun k hk v => ?_⟩
    have : k = 0 := by omega
    subst this
    simpa using hC v
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨C, hC⟩ :=
      (LaplacePair.isTest_iteratedDeriv hφ (n + 1)).1.continuous.bounded_above_of_compact_support
      (LaplacePair.isTest_iteratedDeriv hφ (n + 1)).2
    refine ⟨max K C, fun k hk v => ?_⟩
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (hK k (by omega) v).trans (le_max_left _ _)
    · have : k = n + 1 := by omega
      subst this
      exact (by simpa using hC v : |iteratedDeriv (n + 1) φ v| ≤ C).trans (le_max_right _ _)

lemma isTest_Dop {φ : ℝ → ℝ} (hφ : IsTest φ) (n : ℕ) : IsTest (Dop n φ) := by
  refine ⟨?_, ?_⟩
  · exact ContDiff.sum (fun i _ => contDiff_const.mul (LaplacePair.isTest_iteratedDeriv hφ i).1)
  · refine hφ.2.mono' ?_
    intro v hv
    by_contra hvt
    apply hv
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have : iteratedDeriv i φ v = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hvt (LaplacePair.tsupport_iteratedDeriv_subset φ i h))
    rw [this, mul_zero]

/-- `(1 + r)^m e^{-cr} → 0`. -/
lemma tendsto_one_add_pow_mul_exp_neg (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => (1 + r) ^ m * Real.exp (-(c * r))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => c * (1 + r)) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hc
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp h1
  have h3 := h2.const_mul ((c ^ m)⁻¹ * Real.exp c)
  rw [mul_zero] at h3
  refine h3.congr (fun r => ?_)
  simp only [Function.comp]
  have hcm : c ^ m ≠ 0 := pow_ne_zero _ hc.ne'
  have he : Real.exp c * Real.exp (-(c * (1 + r))) = Real.exp (-(c * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_pow]
  calc (c ^ m)⁻¹ * Real.exp c * (c ^ m * (1 + r) ^ m * Real.exp (-(c * (1 + r))))
      = ((c ^ m)⁻¹ * c ^ m) * (1 + r) ^ m * (Real.exp c * Real.exp (-(c * (1 + r)))) := by ring
    _ = (1 + r) ^ m * Real.exp (-(c * r)) := by rw [inv_mul_cancel₀ hcm, he, one_mul]

/-! ### Convolutions with bounded functions of compact support -/


/-- A bounded measurable function with compact support is integrable. -/
lemma integrable_of_bdd_compact {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ t : ℝ, |g t| ≤ C) (hgs : HasCompactSupport g) : Integrable g volume := by
  have hb : Integrable ((tsupport g).indicator (fun _ : ℝ => C)) volume :=
    (integrable_indicator_iff (isClosed_tsupport g).measurableSet).2
      (integrableOn_const hgs.isCompact.measure_lt_top.ne)
  refine Integrable.mono' hb hgm (ae_of_all _ (fun t => ?_))
  by_cases ht : t ∈ tsupport g
  · rw [indicator_of_mem ht, Real.norm_eq_abs]; exact hC t
  · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht, norm_zero]

/-- `∫ g(s) φ(v - s) ds` is a test function for `g` bounded measurable with compact support. -/
lemma isTest_conv {g φ : ℝ → ℝ} (hgm : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ t : ℝ, |g t| ≤ C) (hgs : HasCompactSupport g) (hφ : IsTest φ) :
    IsTest (fun v : ℝ => ∫ s : ℝ, g s * φ (v - s)) := by
  have hconv : (fun v : ℝ => ∫ s : ℝ, g s * φ (v - s)) =
      convolution g φ (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext v; rw [convolution_def]; simp
  rw [hconv]
  have hgi := integrable_of_bdd_compact hgm hC hgs
  exact ⟨hφ.2.contDiff_convolution_right _ hgi.locallyIntegrable hφ.1,
    hgs.convolution _ hφ.2⟩

/-- `Λ_{g * φ} = Λ_g Λ_φ`, with `Λ_g(z) = ∫ e^{zs} g(s) ds`. -/
lemma testLaplace_conv {g φ : ℝ → ℝ} (hgm : Measurable g) {C : ℝ} (hC : ∀ t : ℝ, |g t| ≤ C)
    (hgs : HasCompactSupport g) (hφ : IsTest φ) (z : ℂ) :
    testLaplace (fun v : ℝ => ∫ s : ℝ, g s * φ (v - s)) z =
      (∫ s : ℝ, Complex.exp (z * (s : ℂ)) * (g s : ℂ)) * testLaplace φ z := by
  obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨S, hS⟩ := hφ.2.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Kφ, hKφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have hKφ0 : 0 ≤ Kφ := (norm_nonneg _).trans (hKφ 0)
  have hgi := integrable_of_bdd_compact hgm.aestronglyMeasurable hC hgs
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → ℂ, H = fun (v s : ℝ) =>
      Complex.exp (z * (v : ℂ)) * (g s : ℂ) * (φ (v - s) : ℂ) := ⟨_, rfl⟩
  have hu : Integrable ((Metric.closedBall (0 : ℝ) (R + S)).indicator
      (fun _ : ℝ => Real.exp (|z.re| * (R + S)) * Kφ)) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall 0 (R + S)).measure_lt_top.ne)
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine (hu.mul_prod hgi.norm).mono' ?_ (ae_of_all _ (fun p => ?_))
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => Complex.exp (z * (p.1 : ℂ)))
          (volume.prod volume) := (by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.exp (z * (p.1 : ℂ))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((g p.2 : ℝ) : ℂ)) (volume.prod volume) :=
        ((Complex.continuous_ofReal.measurable.comp hgm).comp measurable_snd).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((φ (p.1 - p.2) : ℝ) : ℂ))
          (volume.prod volume) := by
        have := hφ.1.continuous
        exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
          ((φ (p.1 - p.2) : ℝ) : ℂ)).aestronglyMeasurable
      have := (h1.mul h2).mul h3
      rw [hH]
      exact this
    · obtain ⟨v, s⟩ := p
      simp only [Function.uncurry_apply_pair, hH]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real]
      by_cases hgs0 : g s = 0
      · rw [hgs0]; simp
      by_cases hφ0 : φ (v - s) = 0
      · rw [hφ0]; simp only [norm_zero, mul_zero]
        exact mul_nonneg (indicator_nonneg (fun w _ => by positivity) v) (norm_nonneg _)
      have hs : s ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport _ hgs0)
      have hvs : v - s ∈ Metric.closedBall (0 : ℝ) S := hS (subset_tsupport _ hφ0)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs hvs
      have hv : v ∈ Metric.closedBall (0 : ℝ) (R + S) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        calc |v| = |(v - s) + s| := by ring_nf
          _ ≤ |v - s| + |s| := abs_add_le _ _
          _ ≤ R + S := by linarith
      rw [indicator_of_mem hv]
      have hre : (z * (v : ℂ)).re = z.re * v := by simp
      rw [hre]
      have he : Real.exp (z.re * v) ≤ Real.exp (|z.re| * (R + S)) := by
        apply Real.exp_le_exp.2
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hv
        calc z.re * v ≤ |z.re * v| := le_abs_self _
          _ = |z.re| * |v| := abs_mul _ _
          _ ≤ |z.re| * (R + S) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      have hφb : ‖φ (v - s)‖ ≤ Kφ := hKφ (v - s)
      calc Real.exp (z.re * v) * ‖g s‖ * ‖φ (v - s)‖
          ≤ Real.exp (|z.re| * (R + S)) * ‖g s‖ * Kφ := by gcongr
        _ = Real.exp (|z.re| * (R + S)) * Kφ * ‖g s‖ := by ring
  calc testLaplace (fun v : ℝ => ∫ s : ℝ, g s * φ (v - s)) z
      = ∫ v : ℝ, ∫ s : ℝ, H v s := by
        unfold testLaplace
        refine integral_congr_ae (ae_of_all _ (fun v => ?_))
        dsimp only
        rw [← integral_complex_ofReal, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ (fun s => ?_))
        rw [hH]
        push_cast
        ring
    _ = ∫ s : ℝ, ∫ v : ℝ, H v s := integral_integral_swap hint
    _ = ∫ s : ℝ, (Complex.exp (z * (s : ℂ)) * (g s : ℂ)) * testLaplace φ z := by
        refine integral_congr_ae (ae_of_all _ (fun s => ?_))
        dsimp only
        have htr := LaplaceFunction.testLaplace_translate φ (-s) z
        unfold testLaplace at htr
        have e1 : (∫ v : ℝ, H v s) = (g s : ℂ) *
            ∫ v : ℝ, Complex.exp (z * (v : ℂ)) * (φ (v + -s) : ℂ) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ (fun v => ?_))
          rw [hH]
          dsimp only
          rw [← sub_eq_add_neg]
          ring
        rw [e1, htr]
        unfold testLaplace
        have e2 : -(((-s : ℝ) : ℂ) * z) = z * (s : ℂ) := by push_cast; ring
        rw [e2]
        ring
    _ = (∫ s : ℝ, Complex.exp (z * (s : ℂ)) * (g s : ℂ)) * testLaplace φ z := integral_mul_const _ _

/-- `∫ e^{zs} ε⁻¹ ψ(s/ε) ds = Λ_ψ(εz)`. -/
lemma integral_exp_mul_dilate (ψ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∫ s : ℝ, Complex.exp (z * (s : ℂ)) * ((ε⁻¹ * ψ (s / ε) : ℝ) : ℂ) =
      testLaplace ψ ((ε : ℂ) * z) := by
  unfold testLaplace
  have h := Measure.integral_comp_inv_mul_left
    (fun u : ℝ => Complex.exp (((ε : ℂ) * z) * (u : ℂ)) * (ψ u : ℂ)) ε
  rw [abs_of_pos hε] at h
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have e1 : ∀ s : ℝ, Complex.exp (z * (s : ℂ)) * ((ε⁻¹ * ψ (s / ε) : ℝ) : ℂ) =
      ((ε⁻¹ : ℝ) : ℂ) * (Complex.exp (((ε : ℂ) * z) * ((ε⁻¹ * s : ℝ) : ℂ)) *
        (ψ (ε⁻¹ * s) : ℂ)) := by
    intro s
    have e2 : ((ε : ℂ) * z) * ((ε⁻¹ * s : ℝ) : ℂ) = z * (s : ℂ) := by
      push_cast; field_simp
    rw [e2, div_eq_inv_mul]
    push_cast
    ring
  simp_rw [e1]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hε.ne', Complex.ofReal_one, one_mul]

/-! ### Solving `(∂ - λ) ψ = φ` with compact support -/


/-- A test supported in `(-δ₁, δ₁)` whose transform does not vanish at a given point. -/
lemma exists_test_laplace_ne_zero (lam : ℂ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ ρ : ℝ → ℝ, IsTest ρ ∧ (∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → ρ s = 0) ∧ testLaplace ρ lam ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨ψ₀, hψ₀def⟩ : ∃ ψ₀ : ℝ → ℝ, ψ₀ = b.normed volume := ⟨_, rfl⟩
  have hψ₀ : IsTest ψ₀ := by rw [hψ₀def]; exact ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
  have hψ₀1 : ∫ v : ℝ, ψ₀ v = 1 := by rw [hψ₀def]; exact b.integral_normed
  have hψ₀s : tsupport ψ₀ = Metric.closedBall 0 1 := by rw [hψ₀def]; exact b.tsupport_normed_eq
  have hΛ0 : testLaplace ψ₀ 0 = 1 := by
    unfold testLaplace
    simp only [zero_mul, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal, hψ₀1, Complex.ofReal_one]
  have hcont := (testLaplaceEntire ψ₀ hψ₀).continuous.continuousAt (x := 0)
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (δ₁ / 2) (η / (2 * (‖lam‖ + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ δ₁ / 2 := by rw [hεdef]; exact min_le_left _ _
  have hε2 : ε ≤ η / (2 * (‖lam‖ + 1)) := by rw [hεdef]; exact min_le_right _ _
  refine ⟨fun s : ℝ => ε⁻¹ * ψ₀ (s / ε), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact contDiff_const.mul (hψ₀.1.comp (contDiff_id.div_const ε))
  · have h := hψ₀.2.comp_homeomorph (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero hε.ne'))
    have e : (fun s : ℝ => ψ₀ (s / ε)) =
        ψ₀ ∘ (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero hε.ne')) := by
      ext s; simp [div_eq_mul_inv]
    have h2 : HasCompactSupport (fun s : ℝ => ψ₀ (s / ε)) := by rw [e]; exact h
    exact h2.mul_left
  · intro s hs
    have hs' : δ₁ ≤ |s| := by
      by_contra hcon
      exact hs (abs_lt.1 (not_le.1 hcon))
    have hout : s / ε ∉ tsupport ψ₀ := by
      rw [hψ₀s, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hε,
        div_le_iff₀ hε]
      linarith
    simp [image_eq_zero_of_notMem_tsupport hout]
  · have h1 : testLaplace (fun s : ℝ => ε⁻¹ * ψ₀ (s / ε)) lam = testLaplace ψ₀ ((ε : ℂ) * lam) :=
      integral_exp_mul_dilate ψ₀ hε lam
    rw [h1]
    intro h0
    have hd : dist ((ε : ℂ) * lam) 0 < η := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      have h3 : ε * ‖lam‖ ≤ η / (2 * (‖lam‖ + 1)) * ‖lam‖ :=
        mul_le_mul_of_nonneg_right hε2 (norm_nonneg _)
      have h4 : η / (2 * (‖lam‖ + 1)) * ‖lam‖ < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg lam]
      linarith
    have := hball hd
    rw [h0, hΛ0, dist_zero_left, norm_one] at this
    norm_num at this

/-- Cauchy–Schwarz for a test supported in `(-δ₁, δ₁)`: `∫ |φ| ≤ √(2δ₁) ‖φ‖₂`. -/
lemma integral_abs_le_sqrt {φ : ℝ → ℝ} (hφ : IsTest φ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hφs : ∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → φ s = 0) :
    ∫ s : ℝ, |φ s| ≤ Real.sqrt (2 * δ₁) * Real.sqrt (∫ s : ℝ, φ s ^ (2 : ℕ)) := by
  have h1 : ∫ s : ℝ, |φ s| = ∫ s in (-δ₁)..δ₁, |φ s| := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro s hs
    rw [hφs s (fun h => hs (Ioo_subset_Ioc_self h)), abs_zero]
  have h2 : ∫ s : ℝ, φ s ^ (2 : ℕ) = ∫ s in (-δ₁)..δ₁, |φ s| ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [sq_abs]
    intro s hs
    rw [hφs s (fun h => hs (Ioo_subset_Ioc_self h)), abs_zero]
    norm_num
  have h3 := DistTools.sq_intervalIntegral_le (by linarith : -δ₁ ≤ δ₁) (u := fun s : ℝ => |φ s|)
    (continuous_abs.comp hφ.1.continuous).continuousOn
  rw [← h1, ← h2] at h3
  rw [← Real.sqrt_mul (by linarith)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have : δ₁ - -δ₁ = 2 * δ₁ := by ring
  rw [this] at h3
  exact h3

lemma contDiff_cexp_mul (w : ℂ) : ContDiff ℝ ∞ (fun v : ℝ => Complex.exp (w * (v : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The solution of `-(Ψ' + λΨ) = φ - cρ` vanishing outside `[-δ₁, δ₁]`, split into real and
imaginary parts: two real tests `Ψ₁, Ψ₂` with `(z - λ)(Λ_{Ψ₁} + i Λ_{Ψ₂}) = Λ_φ - c Λ_ρ`. -/
lemma exists_ode_solution {lam : ℂ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {φ ρ : ℝ → ℝ} (hφ : IsTest φ)
    (hρ : IsTest ρ) (hφs : ∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → φ s = 0)
    (hρs : ∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → ρ s = 0) {c : ℂ}
    (hc : testLaplace φ lam - c * testLaplace ρ lam = 0) :
    ∃ Ψ₁ Ψ₂ : ℝ → ℝ, IsTest Ψ₁ ∧ IsTest Ψ₂ ∧
      (∀ v : ℝ, v ∉ Icc (-δ₁) δ₁ → Ψ₁ v = 0 ∧ Ψ₂ v = 0) ∧
      (∀ z : ℂ, (z - lam) * (testLaplace Ψ₁ z + I * testLaplace Ψ₂ z) =
        testLaplace φ z - c * testLaplace ρ z) ∧
      ∀ v : ℝ, |Ψ₁ v| ≤ Real.exp (|lam.re| * δ₁) ^ 2 *
          ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) ∧
        |Ψ₂ v| ≤ Real.exp (|lam.re| * δ₁) ^ 2 * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (|lam.re| * δ₁) := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hexp_le : ∀ (w : ℂ) (s : ℝ), |w.re| ≤ |lam.re| → |s| ≤ δ₁ →
      ‖Complex.exp (w * (s : ℂ))‖ ≤ E := by
    intro w s hw hs
    rw [Complex.norm_exp, hE]
    apply Real.exp_le_exp.2
    have : (w * (s : ℂ)).re = w.re * s := by simp
    rw [this]
    calc w.re * s ≤ |w.re * s| := le_abs_self _
      _ = |w.re| * |s| := abs_mul _ _
      _ ≤ |lam.re| * δ₁ := mul_le_mul hw hs (abs_nonneg _) (abs_nonneg _)
  have hJ0 : 0 ≤ ∫ s : ℝ, |φ s| := integral_nonneg (fun s => abs_nonneg _)
  have hJρ0 : 0 ≤ ∫ s : ℝ, |ρ s| := integral_nonneg (fun s => abs_nonneg _)
  have hQ0 : 0 ≤ E * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) :=
    mul_nonneg hE0.le (add_nonneg hJ0 (mul_nonneg (norm_nonneg _) hJρ0))
  -- the right side `h = φ - cρ` and `k = e^{λs} h`
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun s : ℝ => (φ s : ℂ) - c * (ρ s : ℂ) := ⟨_, rfl⟩
  have hhc : ContDiff ℝ ∞ h := by
    rw [hh]
    exact (Complex.ofRealCLM.contDiff.comp hφ.1).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hρ.1))
  have hhs : ∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → h s = 0 := by
    intro s hs; rw [hh]; simp [hφs s hs, hρs s hs]
  have hhcs : HasCompactSupport h :=
    HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
      (fun s hs => hhs s (fun hm => hs (Ioo_subset_Icc_self hm)))
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℂ, k = fun s : ℝ => Complex.exp (lam * (s : ℂ)) * h s := ⟨_, rfl⟩
  have hkc : ContDiff ℝ ∞ k := by rw [hk]; exact (contDiff_cexp_mul lam).mul hhc
  have hks : ∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → k s = 0 := by
    intro s hs; rw [hk]; simp [hhs s hs]
  have hkcs : HasCompactSupport k :=
    HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
      (fun s hs => hks s (fun hm => hs (Ioo_subset_Icc_self hm)))
  have hki : Integrable k volume := hkc.continuous.integrable_of_hasCompactSupport hkcs
  have hk0 : ∫ s : ℝ, k s = 0 := by
    have e : (fun s : ℝ => k s) = fun s : ℝ => Complex.exp (lam * (s : ℂ)) * (φ s : ℂ) -
        c * (Complex.exp (lam * (s : ℂ)) * (ρ s : ℂ)) := by
      ext s; rw [hk, hh]; ring
    rw [e, integral_sub (LaplacePair.integrable_exp_mul hφ lam)
      ((LaplacePair.integrable_exp_mul hρ lam).const_mul c), integral_const_mul]
    exact hc
  -- the primitive `H(v) = ∫_{-δ₁}^v k`
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ, H = fun v : ℝ => ∫ s in (-δ₁)..v, k s := ⟨_, rfl⟩
  have hHd : ∀ v : ℝ, HasDerivAt H (k v) v := by
    intro v; rw [hH]; exact (hkc.continuous.integral_hasStrictDerivAt (-δ₁) v).hasDerivAt
  have hH0 : ∀ v : ℝ, v ∉ Ioo (-δ₁) δ₁ → H v = 0 := by
    intro v hv
    rw [hH]
    dsimp only
    rcases le_or_gt v (-δ₁) with hv1 | hv1
    · rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℂ)) (fun s hs => ?_),
        intervalIntegral.integral_zero]
      apply hks
      rw [Set.mem_uIcc] at hs
      intro hmem
      rcases hs with hs | hs <;> linarith [hmem.1, hs.1, hs.2]
    · have hv2 : δ₁ ≤ v := by
        by_contra hcon
        exact hv ⟨hv1, not_le.1 hcon⟩
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => ?_)]
      · exact hk0
      apply hks
      intro hmem
      exact hs ⟨hmem.1, by linarith [hmem.2]⟩
  have hHc : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun v => (hHd v).differentiableAt, ?_⟩
    have : deriv H = k := funext (fun v => (hHd v).deriv)
    rw [this]; exact hkc
  -- the solution `Ψ(v) = -e^{-λv} H(v)`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℂ, Ψ = fun v : ℝ => -(Complex.exp ((-lam) * (v : ℂ)) * H v) :=
    ⟨_, rfl⟩
  have hΨd : ∀ v : ℝ, HasDerivAt Ψ (-lam * Ψ v - h v) v := by
    intro v
    have h1 := ((LaplaceFunction.hasDerivAt_cexp_mul (-lam) v).mul (hHd v)).neg
    rw [hΨ]
    convert h1 using 1
    rw [hk]
    have he : Complex.exp ((-lam) * (v : ℂ)) * Complex.exp (lam * (v : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    linear_combination (h v) * he
  have hΨs : ∀ v : ℝ, v ∉ Ioo (-δ₁) δ₁ → Ψ v = 0 := by
    intro v hv; rw [hΨ]; simp [hH0 v hv]
  have hΨc : ContDiff ℝ ∞ Ψ := by
    rw [hΨ]; exact ((contDiff_cexp_mul (-lam)).mul hHc).neg
  have hΨcs : HasCompactSupport Ψ :=
    HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
      (fun v hv => hΨs v (fun hm => hv (Ioo_subset_Icc_self hm)))
  -- the bound on `Ψ`
  have hkb : ∀ s : ℝ, ‖k s‖ ≤ E * (|φ s| + ‖c‖ * |ρ s|) := by
    intro s
    by_cases hs : s ∈ Ioo (-δ₁) δ₁
    · rw [hk, norm_mul]
      have h1 := hexp_le lam s le_rfl (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
      have h2 : ‖h s‖ ≤ |φ s| + ‖c‖ * |ρ s| := by
        rw [hh]
        calc ‖(φ s : ℂ) - c * (ρ s : ℂ)‖ ≤ ‖(φ s : ℂ)‖ + ‖c * (ρ s : ℂ)‖ := norm_sub_le _ _
          _ = |φ s| + ‖c‖ * |ρ s| := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
      exact mul_le_mul h1 h2 (norm_nonneg _) hE0.le
    · rw [hks s hs, norm_zero]
      exact mul_nonneg hE0.le (add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _)))
  have hkint : ∫ s : ℝ, ‖k s‖ ≤ E * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) := by
    have hφi : Integrable (fun s : ℝ => |φ s|) volume :=
      (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2).abs
    have hρi : Integrable (fun s : ℝ => |ρ s|) volume :=
      (hρ.1.continuous.integrable_of_hasCompactSupport hρ.2).abs
    calc ∫ s : ℝ, ‖k s‖ ≤ ∫ s : ℝ, E * (|φ s| + ‖c‖ * |ρ s|) :=
          integral_mono hki.norm ((hφi.add (hρi.const_mul _)).const_mul _) hkb
      _ = E * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) := by
          rw [integral_const_mul, integral_add hφi (hρi.const_mul _), integral_const_mul]
  have hΨb : ∀ v : ℝ, ‖Ψ v‖ ≤ E ^ 2 * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) := by
    intro v
    by_cases hv : v ∈ Ioo (-δ₁) δ₁
    · rw [hΨ, norm_neg, norm_mul]
      have h1 := hexp_le (-lam) v (by simp) (abs_le.2 ⟨hv.1.le, hv.2.le⟩)
      have h2 : ‖H v‖ ≤ E * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) := by
        rw [hH]
        calc ‖∫ s in (-δ₁)..v, k s‖ ≤ ∫ s in (-δ₁)..v, ‖k s‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith [hv.1])
          _ = ∫ s in Ioc (-δ₁) v, ‖k s‖ := intervalIntegral.integral_of_le (by linarith [hv.1])
          _ ≤ ∫ s : ℝ, ‖k s‖ :=
              setIntegral_le_integral hki.norm (ae_of_all _ (fun s => norm_nonneg _))
          _ ≤ _ := hkint
      calc ‖Complex.exp ((-lam) * (v : ℂ))‖ * ‖H v‖
          ≤ E * (E * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) hE0.le
        _ = E ^ 2 * ((∫ s : ℝ, |φ s|) + ‖c‖ * ∫ s : ℝ, |ρ s|) := by ring
    · rw [hΨs v hv, norm_zero]
      exact mul_nonneg (by positivity) (add_nonneg hJ0 (mul_nonneg (norm_nonneg _) hJρ0))
  refine ⟨fun v : ℝ => (Ψ v).re, fun v : ℝ => (Ψ v).im, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Complex.reCLM.contDiff.comp hΨc
  · exact HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
      (fun v hv => by simp [hΨs v (fun hm => hv (Ioo_subset_Icc_self hm))])
  · exact Complex.imCLM.contDiff.comp hΨc
  · exact HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
      (fun v hv => by simp [hΨs v (fun hm => hv (Ioo_subset_Icc_self hm))])
  · intro v hv
    have := hΨs v (fun hm => hv (Ioo_subset_Icc_self hm))
    simp [this]
  · intro z
    have hcz : Continuous (fun v : ℝ => Complex.exp (z * (v : ℂ))) := (contDiff_cexp_mul z).continuous
    have hΨi : Integrable (fun v : ℝ => Complex.exp (z * (v : ℂ)) * Ψ v) volume :=
      (hcz.mul hΨc.continuous).integrable_of_hasCompactSupport hΨcs.mul_left
    have hhi : Integrable (fun v : ℝ => Complex.exp (z * (v : ℂ)) * h v) volume :=
      (hcz.mul hhc.continuous).integrable_of_hasCompactSupport hhcs.mul_left
    have hre : Integrable (fun v : ℝ => Complex.exp (z * (v : ℂ)) * (((Ψ v).re : ℝ) : ℂ)) volume :=
      (hcz.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hΨc.continuous))).integrable_of_hasCompactSupport
        (LaplacePair.hasCompactSupport_of_vanish (ψ := fun v : ℝ => (Ψ v).re)
          (HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
            (fun v hv => by simp [hΨs v (fun hm => hv (Ioo_subset_Icc_self hm))]))
          (fun v hv => by simp [hv]))
    have him : Integrable (fun v : ℝ => Complex.exp (z * (v : ℂ)) * (((Ψ v).im : ℝ) : ℂ)) volume :=
      (hcz.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hΨc.continuous))).integrable_of_hasCompactSupport
        (LaplacePair.hasCompactSupport_of_vanish (ψ := fun v : ℝ => (Ψ v).im)
          (HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁))
            (fun v hv => by simp [hΨs v (fun hm => hv (Ioo_subset_Icc_self hm))]))
          (fun v hv => by simp [hv]))
    have hsplit : testLaplace (fun v : ℝ => (Ψ v).re) z + I * testLaplace (fun v : ℝ => (Ψ v).im) z =
        ∫ v : ℝ, Complex.exp (z * (v : ℂ)) * Ψ v := by
      unfold testLaplace
      rw [← integral_const_mul, ← integral_add hre (him.const_mul I)]
      refine integral_congr_ae (ae_of_all _ (fun v => ?_))
      dsimp only
      conv_rhs => rw [← Complex.re_add_im (Ψ v)]
      ring
    have hv'cs : HasCompactSupport (fun x : ℝ => -lam * Ψ x - h x) :=
      HasCompactSupport.intro (isCompact_Icc (a := -δ₁) (b := δ₁)) (fun x hx => by
        have hx' : x ∉ Ioo (-δ₁) δ₁ := fun hm => hx (Ioo_subset_Icc_self hm)
        simp [hΨs x hx', hhs x hx'])
    have hv'c : Continuous (fun x : ℝ => -lam * Ψ x - h x) :=
      (continuous_const.mul hΨc.continuous).sub hhc.continuous
    have i1 : Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ)) * (-lam * Ψ x - h x)) volume :=
      (hcz.mul hv'c).integrable_of_hasCompactSupport hv'cs.mul_left
    have i2 : Integrable (fun x : ℝ => z * Complex.exp (z * (x : ℂ)) * Ψ x) volume :=
      ((continuous_const.mul hcz).mul hΨc.continuous).integrable_of_hasCompactSupport hΨcs.mul_left
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun v : ℝ => Complex.exp (z * (v : ℂ))) (v := Ψ)
      (u' := fun v : ℝ => z * Complex.exp (z * (v : ℂ))) (v' := fun v : ℝ => -lam * Ψ v - h v)
      (fun x _ => LaplaceFunction.hasDerivAt_cexp_mul z x) (fun x _ => hΨd x) i1 i2 hΨi
    have hΛh : ∫ v : ℝ, Complex.exp (z * (v : ℂ)) * h v = testLaplace φ z - c * testLaplace ρ z := by
      have e : (fun v : ℝ => Complex.exp (z * (v : ℂ)) * h v) = fun v : ℝ =>
          Complex.exp (z * (v : ℂ)) * (φ v : ℂ) - c * (Complex.exp (z * (v : ℂ)) * (ρ v : ℂ)) := by
        ext v; rw [hh]; ring
      rw [e, integral_sub (LaplacePair.integrable_exp_mul hφ z)
        ((LaplacePair.integrable_exp_mul hρ z).const_mul c), integral_const_mul]
      rfl
    have e1 : ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * (-lam * Ψ x - h x) =
        -lam * (∫ x : ℝ, Complex.exp (z * (x : ℂ)) * Ψ x) -
          ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * h x := by
      rw [← integral_const_mul, ← integral_sub (hΨi.const_mul _) hhi]
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      dsimp only
      ring
    have e2 : ∫ x : ℝ, z * Complex.exp (z * (x : ℂ)) * Ψ x =
        z * ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * Ψ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      dsimp only
      ring
    rw [e1, e2, hΛh] at hibp
    rw [hsplit]
    linear_combination hibp
  · intro v
    exact ⟨(Complex.abs_re_le_norm _).trans (hΨb v), (Complex.abs_im_le_norm _).trans (hΨb v)⟩

/-- `(z - λ) F` is admissible. -/
lemma admissible_sub_mul {F : ℂ → ℂ} (hF : LaplaceAdmissible F) (lam : ℂ) :
    LaplaceAdmissible (fun z : ℂ => (z - lam) * F z) := by
  refine ⟨(differentiableOn_id.sub_const lam).mul hF.1, fun η hη => ?_⟩
  obtain ⟨C, N, hC⟩ := hF.2 η hη
  have hC0 := LaplacePair.polyGrowth_const_nonneg hC
  refine ⟨(1 + ‖lam‖) * C, N + 1, fun z hz => ?_⟩
  rw [norm_mul]
  have h1 : ‖z - lam‖ ≤ (1 + ‖lam‖) * (1 + ‖z‖) := by
    calc ‖z - lam‖ ≤ ‖z‖ + ‖lam‖ := norm_sub_le _ _
      _ ≤ (1 + ‖lam‖) * (1 + ‖z‖) := by nlinarith [norm_nonneg z, norm_nonneg lam]
  calc ‖z - lam‖ * ‖F z‖ ≤ ((1 + ‖lam‖) * (1 + ‖z‖)) * (C * (1 + ‖z‖) ^ N) :=
        mul_le_mul h1 (hC z hz) (norm_nonneg _) (by positivity)
    _ = (1 + ‖lam‖) * C * (1 + ‖z‖) ^ (N + 1) := by ring

/-- `Q F` is admissible for a polynomial `Q`. -/
lemma admissible_poly_mul (Q : Polynomial ℂ) {G : ℂ → ℂ} (hG : LaplaceAdmissible G) :
    LaplaceAdmissible (fun z : ℂ => Q.eval z * G z) := by
  refine ⟨Q.differentiable.differentiableOn.mul hG.1, fun η hη => ?_⟩
  obtain ⟨C, N, hC⟩ := hG.2 η hη
  have hC0 := LaplacePair.polyGrowth_const_nonneg hC
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨(∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * C, Q.natDegree + N,
    fun z hz => ?_⟩
  have hQ : ‖Q.eval z‖ ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) *
      (1 + ‖z‖) ^ Q.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
    rw [norm_mul, norm_pow]
    have hi' : i ≤ Q.natDegree := by simp at hi; omega
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
      _ ≤ (1 + ‖z‖) ^ Q.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi'
  rw [norm_mul]
  calc ‖Q.eval z‖ * ‖G z‖ ≤ ((∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) *
        (1 + ‖z‖) ^ Q.natDegree) * (C * (1 + ‖z‖) ^ N) :=
        mul_le_mul hQ (hC z hz) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * C *
        (1 + ‖z‖) ^ (Q.natDegree + N) := by ring

/-- Two pairings against `G` combine into pairings against `F` when the integrands agree. -/
lemma lapPair_combo {G F : ℂ → ℂ} (hG : LaplaceAdmissible G) (hF : LaplaceAdmissible F)
    {ψ₁ ψ₂ φ ρ : ℝ → ℝ} (hψ₁ : IsTest ψ₁) (hψ₂ : IsTest ψ₂) (hφ : IsTest φ) (hρ : IsTest ρ)
    (c : ℂ)
    (hpt : ∀ t : ℝ, G (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        (testLaplace ψ₁ (((1 : ℝ) : ℂ) + (t : ℂ) * I) +
          I * testLaplace ψ₂ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) =
      F (((1 : ℝ) : ℂ) + (t : ℂ) * I) * (testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I) -
        c * testLaplace ρ (((1 : ℝ) : ℂ) + (t : ℂ) * I))) :
    lapPair G 1 ψ₁ + I * lapPair G 1 ψ₂ = lapPair F 1 φ - c * lapPair F 1 ρ := by
  have i1 := lapPairIntegrable G hG ψ₁ hψ₁ 1 one_pos
  have i2 := lapPairIntegrable G hG ψ₂ hψ₂ 1 one_pos
  have i3 := lapPairIntegrable F hF φ hφ 1 one_pos
  have i4 := lapPairIntegrable F hF ρ hρ 1 one_pos
  have e1 : (∫ t : ℝ, G (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        testLaplace ψ₁ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) +
      I * (∫ t : ℝ, G (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        testLaplace ψ₂ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) =
      (∫ t : ℝ, F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) -
      c * (∫ t : ℝ, F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        testLaplace ρ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul I), ← integral_const_mul,
      ← integral_sub i3 (i4.const_mul c)]
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    dsimp only
    linear_combination hpt t
  unfold lapPair
  linear_combination (1 / (2 * (π : ℂ))) * e1

/-- The linear factor: an `L²` representative of `(∂ - λ) u` near `0` gives one of `u` on a
smaller neighbourhood. -/
lemma l2Rep_linear_step {F : ℂ → ℂ} (hF : LaplaceAdmissible F) (lam : ℂ) {δ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ) (hL2 : HasL2RepOn (fun z : ℂ => (z - lam) * F z) (-δ) δ) :
    HasL2RepOn F (-δ₁) δ₁ := by
  obtain ⟨M, hM⟩ := hL2
  have hG := admissible_sub_mul hF lam
  obtain ⟨ρ, hρ, hρs, hκ⟩ := exists_test_laplace_ne_zero lam hδ₁
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (|lam.re| * δ₁) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by rw [hM']; exact le_max_right _ _
  have hMM' : M ≤ M' := by rw [hM']; exact le_max_left _ _
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℂ, κ = testLaplace ρ lam := ⟨_, rfl⟩
  rw [← hκdef] at hκ
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  obtain ⟨Jρ, hJρ⟩ : ∃ Jρ : ℝ, Jρ = ∫ s : ℝ, |ρ s| := ⟨_, rfl⟩
  have hJρ0 : 0 ≤ Jρ := by rw [hJρ]; exact integral_nonneg (fun s => abs_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * M' * Real.sqrt (2 * δ₁) * E ^ 2 * (1 + E * Jρ / ‖κ‖) +
      E * ‖lapPair F 1 ρ‖ / ‖κ‖ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨A * Real.sqrt (2 * δ₁), fun φ hφ hφsupp => ?_⟩
  have hφs : ∀ s : ℝ, s ∉ Ioo (-δ₁) δ₁ → φ s = 0 :=
    fun s hs => image_eq_zero_of_notMem_tsupport (fun h => hs (hφsupp h))
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = testLaplace φ lam / κ := ⟨_, rfl⟩
  have hc : testLaplace φ lam - c * testLaplace ρ lam = 0 := by
    rw [← hκdef, hcdef, div_mul_cancel₀ _ hκ, sub_self]
  obtain ⟨Ψ₁, Ψ₂, hΨ₁, hΨ₂, hΨs, hΛ, hΨb⟩ := exists_ode_solution hδ₁ hφ hρ hφs hρs hc
  rw [← hE, ← hJρ] at hΨb
  -- the pairing identity
  have hpair := lapPair_combo hG hF hΨ₁ hΨ₂ hφ hρ c (fun t => by
    have := hΛ (((1 : ℝ) : ℂ) + (t : ℂ) * I)
    linear_combination (F (((1 : ℝ) : ℂ) + (t : ℂ) * I)) * this)
  -- the bounds
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ s : ℝ, |φ s| := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg (fun s => abs_nonneg _)
  rw [← hJ] at hΨb
  have hJCS : J ≤ Real.sqrt (2 * δ₁) * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ)) := by
    rw [hJ]; exact integral_abs_le_sqrt hφ hδ₁ hφs
  have hΛφ : ‖testLaplace φ lam‖ ≤ E * J := by
    unfold testLaplace
    have hφi : Integrable (fun s : ℝ => |φ s|) volume :=
      (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2).abs
    calc ‖∫ v : ℝ, Complex.exp (lam * (v : ℂ)) * (φ v : ℂ)‖
        ≤ ∫ v : ℝ, ‖Complex.exp (lam * (v : ℂ)) * (φ v : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, E * |φ v| := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun v => norm_nonneg _))
            (hφi.const_mul E) (ae_of_all _ (fun v => ?_))
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hv : v ∈ Ioo (-δ₁) δ₁
          · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [Complex.norm_exp, hE]
            apply Real.exp_le_exp.2
            have : (lam * (v : ℂ)).re = lam.re * v := by simp
            rw [this]
            calc lam.re * v ≤ |lam.re * v| := le_abs_self _
              _ = |lam.re| * |v| := abs_mul _ _
              _ ≤ |lam.re| * δ₁ :=
                  mul_le_mul_of_nonneg_left (abs_le.2 ⟨hv.1.le, hv.2.le⟩) (abs_nonneg _)
          · rw [hφs v hv, abs_zero, mul_zero, mul_zero]
      _ = E * J := by rw [integral_const_mul, hJ]
  have hcb : ‖c‖ ≤ E * J / ‖κ‖ := by
    rw [hcdef, norm_div]; exact div_le_div_of_nonneg_right hΛφ hκ0.le
  have hΨL2 : ∀ Ψ : ℝ → ℝ, IsTest Ψ → (∀ v : ℝ, v ∉ Icc (-δ₁) δ₁ → Ψ v = 0) →
      (∀ v : ℝ, |Ψ v| ≤ E ^ 2 * (J + ‖c‖ * Jρ)) →
      Real.sqrt (∫ v : ℝ, Ψ v ^ (2 : ℕ)) ≤ Real.sqrt (2 * δ₁) * (E ^ 2 * (J + ‖c‖ * Jρ)) := by
    intro Ψ hΨ hΨs' hΨb'
    have hQ0 : 0 ≤ E ^ 2 * (J + ‖c‖ * Jρ) := (abs_nonneg _).trans (hΨb' 0)
    have hint : ∫ v : ℝ, Ψ v ^ (2 : ℕ) ≤ 2 * δ₁ * (E ^ 2 * (J + ‖c‖ * Jρ)) ^ 2 := by
      have hbi : Integrable ((Icc (-δ₁) δ₁).indicator
          (fun _ : ℝ => (E ^ 2 * (J + ‖c‖ * Jρ)) ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
      calc ∫ v : ℝ, Ψ v ^ (2 : ℕ)
          ≤ ∫ v : ℝ, (Icc (-δ₁) δ₁).indicator (fun _ : ℝ => (E ^ 2 * (J + ‖c‖ * Jρ)) ^ 2) v :=
            integral_mono (integrable_sq_of_isTest hΨ) hbi (fun v => by
              by_cases hv : v ∈ Icc (-δ₁) δ₁
              · rw [indicator_of_mem hv, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hΨb' v) 2
              · rw [indicator_of_notMem hv, hΨs' v hv]; norm_num)
        _ = 2 * δ₁ * (E ^ 2 * (J + ‖c‖ * Jρ)) ^ 2 := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const,
              Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
            ring
    calc Real.sqrt (∫ v : ℝ, Ψ v ^ (2 : ℕ))
        ≤ Real.sqrt (2 * δ₁ * (E ^ 2 * (J + ‖c‖ * Jρ)) ^ 2) := Real.sqrt_le_sqrt hint
      _ = Real.sqrt (2 * δ₁) * (E ^ 2 * (J + ‖c‖ * Jρ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hQ0]
  have hsupp : ∀ Ψ : ℝ → ℝ, (∀ v : ℝ, v ∉ Icc (-δ₁) δ₁ → Ψ v = 0) →
      tsupport Ψ ⊆ Ioo (-δ) δ := by
    intro Ψ hΨs'
    have : tsupport Ψ ⊆ Icc (-δ₁) δ₁ :=
      closure_minimal (fun v hv => by by_contra h; exact hv (hΨs' v h)) isClosed_Icc
    exact this.trans (Icc_subset_Ioo (by linarith) (by linarith))
  have hb1 := hM Ψ₁ hΨ₁ (hsupp Ψ₁ (fun v hv => (hΨs v hv).1))
  have hb2 := hM Ψ₂ hΨ₂ (hsupp Ψ₂ (fun v hv => (hΨs v hv).2))
  have hL1 := hΨL2 Ψ₁ hΨ₁ (fun v hv => (hΨs v hv).1) (fun v => (hΨb v).1)
  have hL2' := hΨL2 Ψ₂ hΨ₂ (fun v hv => (hΨs v hv).2) (fun v => (hΨb v).2)
  have hdecomp : lapPair F 1 φ = lapPair (fun z : ℂ => (z - lam) * F z) 1 Ψ₁ +
      I * lapPair (fun z : ℂ => (z - lam) * F z) 1 Ψ₂ + c * lapPair F 1 ρ := by
    rw [hpair]; ring
  have hsq1 := Real.sqrt_nonneg (∫ v : ℝ, Ψ₁ v ^ (2 : ℕ))
  have hsq2 := Real.sqrt_nonneg (∫ v : ℝ, Ψ₂ v ^ (2 : ℕ))
  have hsδ := Real.sqrt_nonneg (2 * δ₁)
  calc ‖lapPair F 1 φ‖
      ≤ ‖lapPair (fun z : ℂ => (z - lam) * F z) 1 Ψ₁‖ +
          ‖lapPair (fun z : ℂ => (z - lam) * F z) 1 Ψ₂‖ + ‖c‖ * ‖lapPair F 1 ρ‖ := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul c]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ M' * Real.sqrt (∫ v : ℝ, Ψ₁ v ^ (2 : ℕ)) + M' * Real.sqrt (∫ v : ℝ, Ψ₂ v ^ (2 : ℕ)) +
          ‖c‖ * ‖lapPair F 1 ρ‖ := by
        gcongr
        · exact hb1.trans (mul_le_mul_of_nonneg_right hMM' hsq1)
        · exact hb2.trans (mul_le_mul_of_nonneg_right hMM' hsq2)
    _ ≤ M' * (Real.sqrt (2 * δ₁) * (E ^ 2 * (J + ‖c‖ * Jρ))) +
          M' * (Real.sqrt (2 * δ₁) * (E ^ 2 * (J + ‖c‖ * Jρ))) +
          (E * J / ‖κ‖) * ‖lapPair F 1 ρ‖ := by
        gcongr
    _ = 2 * M' * Real.sqrt (2 * δ₁) * E ^ 2 * (J + ‖c‖ * Jρ) +
          (E * J / ‖κ‖) * ‖lapPair F 1 ρ‖ := by ring
    _ ≤ 2 * M' * Real.sqrt (2 * δ₁) * E ^ 2 * (J + (E * J / ‖κ‖) * Jρ) +
          (E * J / ‖κ‖) * ‖lapPair F 1 ρ‖ := by
        gcongr
    _ = A * J := by rw [hA]; field_simp
    _ ≤ A * (Real.sqrt (2 * δ₁) * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ))) := by gcongr
    _ = A * Real.sqrt (2 * δ₁) * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ)) := by ring

end PairingTools

open PairingTools LaplacePair

/-- `Λ_{(1-∂)^n φ} = (1+z)^n Λ_φ`, with `(1-∂)^n φ = ∑ (n choose i) (-1)^i φ^{(i)}`. -/
lemma PairingTools.testLaplace_one_sub_deriv_pow {φ : ℝ → ℝ} (hφ : IsTest φ) (n : ℕ) (z : ℂ) :
    testLaplace (fun v : ℝ => ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (-1) ^ i * iteratedDeriv i φ v) z = (1 + z) ^ n * testLaplace φ z := by
  have hi : ∀ i ∈ Finset.range (n + 1), Integrable (fun v : ℝ =>
      ((n.choose i : ℂ) * (-1) ^ i) * (Complex.exp (z * (v : ℂ)) *
        ((iteratedDeriv i φ v : ℝ) : ℂ))) volume :=
    fun i _ => (LaplacePair.integrable_exp_mul (isTest_iteratedDeriv hφ i) z).const_mul _
  calc testLaplace (fun v : ℝ => ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (-1) ^ i * iteratedDeriv i φ v) z
      = ∫ v : ℝ, ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℂ) * (-1) ^ i) * (Complex.exp (z * (v : ℂ)) *
          ((iteratedDeriv i φ v : ℝ) : ℂ)) := by
        unfold testLaplace
        refine integral_congr_ae (ae_of_all _ (fun v => ?_))
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℂ) * (-1) ^ i) * testLaplace (iteratedDeriv i φ) z := by
        rw [integral_finsetSum _ hi]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_const_mul]; rfl
    _ = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℂ) * (-1) ^ i) * ((-z) ^ i * testLaplace φ z) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [testLaplace_iteratedDeriv hφ]
    _ = (1 + z) ^ n * testLaplace φ z := by
        rw [add_comm (1 : ℂ) z, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [one_pow, mul_one]
        have : ((-1 : ℂ)) ^ i * (-z) ^ i = z ^ i := by rw [← mul_pow]; ring
        linear_combination ((n.choose i : ℂ) * testLaplace φ z) * this

/-- `(1-∂)^n φ` is a test function. -/
lemma PairingTools.isTest_one_sub_deriv_pow {φ : ℝ → ℝ} (hφ : IsTest φ) (n : ℕ) :
    IsTest (fun v : ℝ => ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (-1) ^ i * iteratedDeriv i φ v) := by
  refine ⟨?_, ?_⟩
  · exact ContDiff.sum (fun i _ => contDiff_const.mul (isTest_iteratedDeriv hφ i).1)
  · refine hφ.2.mono' ?_
    intro v hv
    by_contra hvt
    apply hv
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have : iteratedDeriv i φ v = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hvt (tsupport_iteratedDeriv_subset φ i h))
    rw [this, mul_zero]

lemma PairingTools.one_add_pow_ne_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) : (1 + z) ^ n ≠ 0 := by
  apply pow_ne_zero
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- **Round 4a, block C.** The continuous primitive of an admissible function. -/
theorem primitiveRep : PrimitiveRep := by
  intro F hF η hη hη1
  obtain ⟨C, N, hC⟩ := hF.2 η hη
  have hC0 : 0 ≤ C := polyGrowth_const_nonneg hC
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = fun z : ℂ => F z / (1 + z) ^ (N + 2) := ⟨_, rfl⟩
  have hG : LineData G η (C * 2 ^ (N + 2)) := by
    refine ⟨hη, fun z hz => ?_, by positivity, fun z hz => ?_⟩
    · have hFd : DifferentiableAt ℂ F z :=
        hF.1.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
      rw [hGdef]
      exact hFd.div (((differentiableAt_const _).add differentiableAt_id).pow _)
        (one_add_pow_ne_zero hz _)
    · rw [hGdef]
      exact div_pow_bound hη hC hz
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℂ, f = fun v : ℝ => (1 / (2 * π) : ℂ) * lineInv G η v :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by rw [hfdef]; exact continuous_const.mul hG.lineInv_continuous
  have hlap : ∀ z : ℂ, η < z.re → (∫ v : ℝ, Complex.exp (-(z * (v : ℂ))) * f v) = G z := by
    intro z hz; rw [hfdef]; exact hG.laplace_prim hz
  refine ⟨N + 2, f, hfc, fun v hv => ?_, ⟨C * 2 ^ (N + 2) / 2, fun v => ?_⟩,
    fun z hz => ?_, fun φ hφ => ?_⟩
  · rw [hfdef]; simp only [hG.lineInv_eq_zero_of_nonpos hv, mul_zero]
  · rw [hfdef]; exact hG.prim_bound v
  · rw [hlap z hz, hGdef]
    field_simp [one_add_pow_ne_zero (hη.trans hz) (N + 2)]
  · have hψ := isTest_one_sub_deriv_pow hφ (N + 2)
    have hint : Integrable (fun v : ℝ => ((Real.exp (-v) : ℝ) : ℂ) * f v) volume := by
      have := hG.prim_integrable hη1
      rw [hfdef]
      simpa using this
    have h1 := lapPairFunctionC f hfc.aestronglyMeasurable hint _ hψ
    have h2 : lapPair (fun z : ℂ => ∫ v : ℝ, Complex.exp (-(z * (v : ℂ))) * f v) 1
        (fun v : ℝ => ∑ i ∈ Finset.range (N + 2 + 1),
          ((N + 2).choose i : ℝ) * (-1) ^ i * iteratedDeriv i φ v) = lapPair F 1 φ := by
      unfold lapPair
      congr 1
      refine integral_congr_ae (ae_of_all _ (fun t => ?_))
      have hz : η < (((1 : ℝ) : ℂ) + (t : ℂ) * I).re := by simp; linarith
      have hz0 : 0 < (((1 : ℝ) : ℂ) + (t : ℂ) * I).re := by simp
      simp only
      rw [hlap _ hz, testLaplace_one_sub_deriv_pow hφ, hGdef]
      have := one_add_pow_ne_zero hz0 (N + 2)
      field_simp
    rw [← h2, ← h1]
    refine integral_congr_ae (ae_of_all _ (fun v => ?_))
    push_cast
    ring


/-- **Round 4a, block C.** Values on the real axis from an `L²` representative near `0`,
assuming `PrimitiveRep`. -/
theorem PairingTools.valueFromL2Rep_of (hprim : PrimitiveRep) : ValueFromL2Rep := by
  intro F hF δ hδ hL2
  obtain ⟨M, hM⟩ := hL2
  obtain ⟨n, f, hfc, hf0, ⟨Cf, hCf⟩, hlap, hpair⟩ :=
    hprim F hF (1 / 2) (by norm_num) (by norm_num)
  -- the cutoff `χ`
  let χb : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, by positivity, by linarith⟩
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = ⇑χb := ⟨_, rfl⟩
  have hχc : ContDiff ℝ ∞ χ := by rw [hχdef]; exact χb.contDiff
  have hχs : HasCompactSupport χ := by rw [hχdef]; exact χb.hasCompactSupport
  have hχ0 : ∀ v : ℝ, 0 ≤ χ v := fun v => by rw [hχdef]; exact χb.nonneg
  have hχ1 : ∀ v : ℝ, χ v ≤ 1 := fun v => by rw [hχdef]; exact χb.le_one
  have hχe : ∀ v : ℝ, |v| ≤ δ / 2 → χ v = 1 := by
    intro v hv
    rw [hχdef]
    exact χb.one_of_mem_closedBall (by simpa [Real.dist_eq] using hv)
  have hχsupp : tsupport χ ⊆ Ioo (-δ) δ := by
    rw [hχdef, χb.tsupport_eq]
    intro v hv
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hv
    have h1 : χb.rOut = 3 * δ / 4 := rfl
    rw [h1] at hv
    constructor <;> linarith [hv.1, hv.2]
  obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv (⟨hχc, hχs⟩ : IsTest χ) n
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have hCf0 : 0 ≤ Cf := by
    have := (norm_nonneg _).trans (hCf 0)
    simpa using this
  -- the class of tests and the weak-null argument
  obtain ⟨P, hPdef⟩ : ∃ P : (ℝ → ℝ) → Prop, P = fun φ : ℝ → ℝ => IsTest φ ∧
      tsupport φ ⊆ Ioo (-δ) δ := ⟨_, rfl⟩
  have hP0 : P (fun _ : ℝ => 0) := by
    rw [hPdef]
    refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
    have : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := tsupport_zero
    rw [this]; exact empty_subset _
  have hPadd : ∀ φ ψ : ℝ → ℝ, P φ → P ψ → ∀ s : ℝ, P (fun v : ℝ => φ v + s * ψ v) := by
    intro φ ψ hφ hψ s
    rw [hPdef] at hφ hψ ⊢
    refine ⟨⟨hφ.1.1.add (contDiff_const.mul hψ.1.1), hφ.1.2.add hψ.1.2.mul_left⟩, ?_⟩
    exact (tsupport_add _ _).trans (union_subset hφ.2 ((tsupport_mul_subset_right).trans hψ.2))
  have hsq : ∀ φ ψ : ℝ → ℝ, P φ → P ψ → ∀ s : ℝ,
      ∫ v : ℝ, (φ v + s * ψ v) ^ (2 : ℕ) =
        (∫ v : ℝ, φ v ^ (2 : ℕ)) + 2 * s * (∫ v : ℝ, φ v * ψ v) +
          s ^ 2 * ∫ v : ℝ, ψ v ^ (2 : ℕ) := by
    intro φ ψ hφ hψ s
    rw [hPdef] at hφ hψ
    have h1 := integrable_sq_of_isTest hφ.1
    have h2 := integrable_mul_of_isTest hφ.1 hψ.1
    have h3 := integrable_sq_of_isTest hψ.1
    have h2' : Integrable (fun v : ℝ => 2 * s * (φ v * ψ v)) volume := h2.const_mul _
    have h12 : Integrable (fun v : ℝ => φ v ^ (2 : ℕ) + 2 * s * (φ v * ψ v)) volume := h1.add h2'
    have h3' : Integrable (fun v : ℝ => s ^ 2 * ψ v ^ (2 : ℕ)) volume := h3.const_mul _
    calc ∫ v : ℝ, (φ v + s * ψ v) ^ (2 : ℕ)
        = ∫ v : ℝ, ((φ v ^ (2 : ℕ) + 2 * s * (φ v * ψ v)) + s ^ 2 * ψ v ^ (2 : ℕ)) := by
          congr 1; ext v; ring
      _ = (∫ v : ℝ, (φ v ^ (2 : ℕ) + 2 * s * (φ v * ψ v))) + ∫ v : ℝ, s ^ 2 * ψ v ^ (2 : ℕ) :=
          integral_add h12 h3'
      _ = ((∫ v : ℝ, φ v ^ (2 : ℕ)) + ∫ v : ℝ, 2 * s * (φ v * ψ v)) +
            ∫ v : ℝ, s ^ 2 * ψ v ^ (2 : ℕ) := by rw [integral_add h1 h2']
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hg : ∀ᶠ r : ℝ in atTop, P (valTest χ r) := by
    refine Eventually.of_forall (fun r => ?_)
    rw [hPdef]
    exact ⟨isTest_valTest hχc hχs r, (tsupport_valTest_subset r).trans hχsupp⟩
  have hB : ∀ᶠ r : ℝ in atTop, ∫ v : ℝ, valTest χ r v ^ (2 : ℕ) ≤ Real.exp 2 / 2 := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact integral_sq_valTest_le hχc hχs hχ0 hχ1 hr
  have hweak : ∀ φ : ℝ → ℝ, P φ →
      Tendsto (fun r : ℝ => ∫ v : ℝ, φ v * valTest χ r v) atTop (𝓝 0) := by
    intro φ hφ
    rw [hPdef] at hφ
    obtain ⟨C, hC⟩ := hφ.1.1.continuous.bounded_above_of_compact_support hφ.1.2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hT : Tendsto (fun r : ℝ => C * Real.exp 1 * (Real.sqrt r)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (C * Real.exp 1)
      simpa using this
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hint : Integrable (fun v : ℝ => |valTest χ r v|) volume :=
      (integrable_of_isTest (isTest_valTest hχc hχs r)).abs
    calc ‖∫ v : ℝ, φ v * valTest χ r v‖ ≤ ∫ v : ℝ, ‖φ v * valTest χ r v‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, C * |valTest χ r v| := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun v => norm_nonneg _))
            (hint.const_mul C) (ae_of_all _ (fun v => ?_))
          dsimp only
          rw [norm_mul, Real.norm_eq_abs (valTest χ r v)]
          exact mul_le_mul_of_nonneg_right (hC v) (abs_nonneg _)
      _ = C * ∫ v : ℝ, |valTest χ r v| := integral_const_mul _ _
      _ ≤ C * (Real.exp 1 / Real.sqrt r) := by
          gcongr; exact integral_abs_valTest_le hχc hχs hχ0 hχ1 hr
      _ = C * Real.exp 1 * (Real.sqrt r)⁻¹ := by ring
  have hlinC : ∀ φ ψ : ℝ → ℝ, P φ → P ψ → ∀ s : ℝ,
      lapPair F 1 (fun v : ℝ => φ v + s * ψ v) = lapPair F 1 φ + (s : ℂ) * lapPair F 1 ψ := by
    intro φ ψ hφ hψ s
    rw [hPdef] at hφ hψ
    exact (lapPairLinear_holds F F hF hF φ ψ hφ.1 hψ.1 1 one_pos 0 s).2
  have hbdC : ∀ φ : ℝ → ℝ, P φ → ‖lapPair F 1 φ‖ ≤ M * Real.sqrt (∫ v : ℝ, φ v ^ (2 : ℕ)) := by
    intro φ hφ
    rw [hPdef] at hφ
    exact hM φ hφ.1 hφ.2
  have hre := weak_null (W := fun φ : ℝ → ℝ => (lapPair F 1 φ).re) hP0 hPadd
    (fun φ ψ hφ hψ s => by rw [hlinC φ ψ hφ hψ s]; simp)
    (fun φ hφ => (Complex.abs_re_le_norm _).trans (hbdC φ hφ)) hsq (fun r : ℝ => valTest χ r)
    hg hB hweak
  have him := weak_null (W := fun φ : ℝ → ℝ => (lapPair F 1 φ).im) hP0 hPadd
    (fun φ ψ hφ hψ s => by rw [hlinC φ ψ hφ hψ s]; simp)
    (fun φ hφ => (Complex.abs_im_le_norm _).trans (hbdC φ hφ)) hsq (fun r : ℝ => valTest χ r)
    hg hB hweak
  have hnull : Tendsto (fun r : ℝ => lapPair F 1 (valTest χ r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r => Complex.norm_le_abs_re_add_abs_im _) ?_
    have := (hre.abs).add (him.abs)
    simpa using this
  -- the comparison `√r F(r) ≈ ⟨u, valTest χ r⟩`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ n * K + 1 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hbnd : Tendsto (fun r : ℝ => 2 * Cf * A * Real.exp (δ / 4) *
      ((1 + r) ^ (n + 1) * Real.exp (-(δ / 2 * r)))) atTop (𝓝 0) := by
    have := (tendsto_one_add_pow_mul_exp_neg (n + 1) (by positivity : 0 < δ / 2)).const_mul
      (2 * Cf * A * Real.exp (δ / 4))
    simpa using this
  have hcomp : Tendsto (fun r : ℝ => lapPair F 1 (valTest χ r) - (Real.sqrt r : ℂ) * F r)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbnd
    filter_upwards [eventually_ge_atTop (max 1 (1 / δ))] with r hr
    have hr1 : 1 ≤ r := le_of_max_le_left hr
    have hrδ : 1 / δ ≤ r := le_of_max_le_right hr
    have hr0 : 0 < r := by linarith
    have hra : 1 / (2 * r) ≤ δ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ] at hrδ
      nlinarith
    have hψ := isTest_valTest hχc hχs r
    have e1 : lapPair F 1 (valTest χ r) = ∫ v : ℝ, f v * ((Dop n (valTest χ r) v : ℝ) : ℂ) := by
      rw [hpair _ hψ]
      refine integral_congr_ae (ae_of_all _ (fun v => ?_))
      simp only [Dop]
      push_cast
      ring
    have e2 : (Real.sqrt r : ℂ) * F r = ∫ v : ℝ, f v *
        ((Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v) : ℝ) : ℂ) := by
      rw [hlap (r : ℂ) (by simp; linarith), ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ (fun v => ?_))
      dsimp only
      have : Complex.exp (-((r : ℂ) * (v : ℂ))) = ((Real.exp ((-r) * v) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring_nf
      rw [this]
      push_cast
      ring
    have hi1 : Integrable (fun v : ℝ => f v * ((Dop n (valTest χ r) v : ℝ) : ℂ)) volume := by
      have hD := isTest_Dop hψ n
      refine (hfc.mul (Complex.continuous_ofReal.comp hD.1.continuous)).integrable_of_hasCompactSupport ?_
      exact (hD.2.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).mul_left
    have hi2 : Integrable (fun v : ℝ => f v *
        ((Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v) : ℝ) : ℂ)) volume := by
      have hb : Integrable ((Ioi (0 : ℝ)).indicator (fun v : ℝ =>
          Cf * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v))) volume :=
        IntegrableOn.integrable_indicator
          ((integrableOn_exp_mul_Ioi (by linarith : 1 / 2 - r < 0) 0).const_mul _)
          measurableSet_Ioi
      refine Integrable.mono' hb ?_ (ae_of_all _ (fun v => ?_))
      · exact (hfc.mul (by fun_prop)).aestronglyMeasurable
      · by_cases hv : 0 < v
        · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv), norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc ‖f v‖ * (Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v))
              ≤ Cf * Real.exp (1 / 2 * v) * (Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v)) := by
                gcongr; exact hCf v
            _ = Cf * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v) := by
                rw [show (1 / 2 - r) * v = 1 / 2 * v + (-r) * v by ring, Real.exp_add]; ring
        · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv), hf0 v (not_lt.1 hv)]
          simp
    rw [e1, e2, ← integral_sub hi1 hi2]
    have hpt : ∀ v : ℝ, ‖f v * ((Dop n (valTest χ r) v : ℝ) : ℂ) -
        f v * ((Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v) : ℝ) : ℂ)‖ ≤
        (Ici (δ / 2)).indicator (fun v : ℝ =>
          Cf * A * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v)) v := by
      intro v
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases hv0 : v ≤ 0
      · rw [hf0 v hv0, norm_zero, zero_mul]
        exact indicator_nonneg (fun w _ => by positivity) v
      by_cases hv1 : v < δ / 2
      · have hmem : v ∈ Ioo (-1 / (2 * r)) (δ / 2) := by
          refine ⟨?_, hv1⟩
          have : -1 / (2 * r) < 0 := by
            rw [div_neg_iff]; right; exact ⟨by norm_num, by positivity⟩
          linarith
        rw [Dop_valTest_of_mem hχe hr0 hra hmem n, sub_self, abs_zero, mul_zero]
        exact indicator_nonneg (fun w _ => by positivity) v
      · have hv2 : v ∈ Ici (δ / 2) := not_lt.1 hv1
        rw [indicator_of_mem hv2]
        have hvr : -1 / (2 * r) < v := by
          have : -1 / (2 * r) < 0 := by
            rw [div_neg_iff]; right; exact ⟨by norm_num, by positivity⟩
          linarith [not_le.1 hv0]
        have hD := abs_Dop_valTest_le hχc hK hr0 hvr (n := n)
        have hE : |Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v)| =
            Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v) := abs_of_nonneg (by positivity)
        have hdiff : |Dop n (valTest χ r) v - Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v)| ≤
            A * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((-r) * v) := by
          refine (abs_sub _ _).trans ?_
          rw [hE, hA]
          nlinarith [hD]
        calc ‖f v‖ * |Dop n (valTest χ r) v - Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v)|
            ≤ (Cf * Real.exp (1 / 2 * v)) * (A * (Real.sqrt r * (1 + r) ^ n) *
                Real.exp ((-r) * v)) := by
              gcongr
              exact hCf v
          _ = Cf * A * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v) := by
              rw [show (1 / 2 - r) * v = 1 / 2 * v + (-r) * v by ring, Real.exp_add]; ring
    have hbi : Integrable ((Ici (δ / 2)).indicator (fun v : ℝ =>
        Cf * A * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v))) volume := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
      have := ((integrableOn_exp_mul_Ioi (by linarith : 1 / 2 - r < 0) (δ / 2)).const_mul
        (Cf * A * (Real.sqrt r * (1 + r) ^ n)))
      exact (integrableOn_Ici_iff_integrableOn_Ioi).2 this
    calc ‖∫ v : ℝ, (f v * ((Dop n (valTest χ r) v : ℝ) : ℂ) -
          f v * ((Real.sqrt r * (1 + r) ^ n * Real.exp ((-r) * v) : ℝ) : ℂ))‖
        ≤ ∫ v : ℝ, (Ici (δ / 2)).indicator (fun v : ℝ =>
          Cf * A * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v)) v :=
          norm_integral_le_of_norm_le hbi (ae_of_all _ hpt)
      _ = ∫ v : ℝ in Ici (δ / 2),
          Cf * A * (Real.sqrt r * (1 + r) ^ n) * Real.exp ((1 / 2 - r) * v) :=
          integral_indicator measurableSet_Ici
      _ = Cf * A * (Real.sqrt r * (1 + r) ^ n) *
          (Real.exp ((1 / 2 - r) * (δ / 2)) / (r - 1 / 2)) := by
          rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
            integral_exp_mul_Ioi (by linarith : 1 / 2 - r < 0)]
          congr 1
          rw [neg_div, ← div_neg, neg_sub]
      _ ≤ 2 * Cf * A * Real.exp (δ / 4) * ((1 + r) ^ (n + 1) * Real.exp (-(δ / 2 * r))) := by
          have hsq : Real.sqrt r ≤ r := by
            have h1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 hr1
            nlinarith [Real.mul_self_sqrt hr0.le]
          have he : Real.exp ((1 / 2 - r) * (δ / 2)) = Real.exp (δ / 4) * Real.exp (-(δ / 2 * r)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          have hr2 : 0 < r - 1 / 2 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hr2]
          have hpos : 0 ≤ Cf * A * Real.exp (δ / 4) * Real.exp (-(δ / 2 * r)) * (1 + r) ^ n := by
            positivity
          have key : Real.sqrt r ≤ 2 * (1 + r) * (r - 1 / 2) := by nlinarith
          calc Cf * A * (Real.sqrt r * (1 + r) ^ n) * (Real.exp (δ / 4) * Real.exp (-(δ / 2 * r)))
              = (Cf * A * Real.exp (δ / 4) * Real.exp (-(δ / 2 * r)) * (1 + r) ^ n) * Real.sqrt r := by
                ring
            _ ≤ (Cf * A * Real.exp (δ / 4) * Real.exp (-(δ / 2 * r)) * (1 + r) ^ n) *
                (2 * (1 + r) * (r - 1 / 2)) := by gcongr
            _ = 2 * Cf * A * Real.exp (δ / 4) * ((1 + r) ^ (n + 1) * Real.exp (-(δ / 2 * r))) *
                (r - 1 / 2) := by ring
  have hfin := hnull.sub hcomp
  simp only [sub_sub_cancel, sub_zero] at hfin
  exact hfin


/-- **Round 4a, block C.** Values on the real axis from an `L²` representative near `0`. -/
theorem valueFromL2Rep : ValueFromL2Rep := PairingTools.valueFromL2Rep_of primitiveRep

/-- **Round 4a, block C.** Positivity gives boundedness. -/
theorem positiveBounded : PositiveBounded := by
  intro L a b hlin hpos c d hac hdb
  have hL0 : L (fun _ : ℝ => 0) = 0 := by
    have h0 : IsTest (fun _ : ℝ => (0 : ℝ)) := ⟨contDiff_const, HasCompactSupport.zero⟩
    have := hlin _ _ h0 h0 1
    simp only [mul_zero, add_zero, one_mul] at this
    linarith
  by_cases hcd : d < c
  · refine ⟨0, fun φ _ hφ K _ => ?_⟩
    have : φ = fun _ : ℝ => 0 := by
      funext v
      by_contra hv
      have : v ∈ tsupport φ := subset_tsupport φ hv
      have := hφ this
      exact absurd (this.1.trans this.2) (not_le.2 hcd)
    simp [this, hL0]
  rw [not_lt] at hcd
  set e : ℝ := min (c - a) (b - d) / 3 with he
  have he0 : 0 < e := by have := lt_min (sub_pos.2 hac) (sub_pos.2 hdb); positivity
  let χb : ContDiffBump ((c + d) / 2) :=
    ⟨(d - c) / 2 + e, (d - c) / 2 + 2 * e, by linarith, by linarith⟩
  let χ : ℝ → ℝ := χb
  have hχ : IsTest χ := ⟨χb.contDiff, χb.hasCompactSupport⟩
  have hχ1 : ∀ v : ℝ, v ∈ Icc c d → χ v = 1 := by
    intro v hv
    refine χb.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [χb] <;> linarith [hv.1, hv.2]
  have hχsupp : tsupport χ ⊆ Ioo a b := by
    rw [χb.tsupport_eq]
    intro v hv
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hv
    have h1 : e ≤ (c - a) / 3 := by rw [he]; gcongr; exact min_le_left _ _
    have h2 : e ≤ (b - d) / 3 := by rw [he]; gcongr; exact min_le_right _ _
    simp only [χb] at hv
    constructor <;> linarith [hv.1, hv.2]
  refine ⟨L χ, fun φ hφ hφs K hK => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hKχ : L (fun v : ℝ => K * χ v) = K * L χ := by
    have := hlin _ _ (⟨contDiff_const, HasCompactSupport.zero⟩ : IsTest (fun _ : ℝ => (0 : ℝ)))
      hχ K
    simpa [hL0] using this
  have hKχt : IsTest (fun v : ℝ => K * χ v) :=
    ⟨contDiff_const.mul hχ.1, hχ.2.mul_left⟩
  have hφout : ∀ v : ℝ, v ∉ Icc c d → φ v = 0 := fun v hv =>
    image_eq_zero_of_notMem_tsupport (fun h => hv (hφs h))
  have hsupp : ∀ r : ℝ, tsupport (fun v : ℝ => K * χ v + r * φ v) ⊆ Ioo a b := by
    intro r
    refine (tsupport_add _ _).trans (union_subset ?_ ?_)
    · exact (tsupport_mul_subset_right).trans hχsupp
    · refine (tsupport_mul_subset_right).trans (hφs.trans fun v hv => ?_)
      exact ⟨hac.trans_le hv.1, hv.2.trans_lt hdb⟩
  have hnonneg : ∀ r : ℝ, |r| = 1 → ∀ v : ℝ, 0 ≤ K * χ v + r * φ v := by
    intro r hr v
    by_cases hv : v ∈ Icc c d
    · rw [hχ1 v hv, mul_one]
      have := hK v
      have : |r * φ v| ≤ K := by rw [abs_mul, hr, one_mul]; exact this
      linarith [neg_abs_le (r * φ v)]
    · rw [hφout v hv, mul_zero, add_zero]
      exact mul_nonneg hK0 (χb.nonneg)
  have htest : ∀ r : ℝ, IsTest (fun v : ℝ => K * χ v + r * φ v) := fun r =>
    ⟨hKχt.1.add (contDiff_const.mul hφ.1), hKχt.2.add hφ.2.mul_left⟩
  have hp := hpos _ (htest 1) (hnonneg 1 (by simp)) (hsupp 1)
  have hm := hpos _ (htest (-1)) (hnonneg (-1) (by simp)) (hsupp (-1))
  rw [hlin _ _ hKχt hφ, hKχ] at hp hm
  rw [abs_le]
  constructor <;> nlinarith


/-- **Round 4a, block C.** Mollification. -/
theorem mollifierPairing : MollifierPairing := by
  intro F hF ψ φ hψ hφ hψ1
  obtain ⟨B, hB0, hB⟩ := LaplacePair.exists_tsupport_Iic hψ.2
  obtain ⟨Cψ, hCψ⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hΛψ0 : testLaplace ψ 0 = 1 := by
    unfold testLaplace
    simp only [zero_mul, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal, hψ1, Complex.ofReal_one]
  -- the pairing for `ε > 0`
  have hform : ∀ ε : ℝ, 0 < ε →
      lapPair F 1 (fun v : ℝ => ∫ s : ℝ, ε⁻¹ * ψ (s / ε) * φ (v - s)) =
        (1 / (2 * π) : ℂ) * ∫ t : ℝ, F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
          (testLaplace ψ ((ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I)) *
            testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro ε hε
    have hgm : Measurable (fun s : ℝ => ε⁻¹ * ψ (s / ε)) :=
      (measurable_const.mul (hψ.1.continuous.measurable.comp (measurable_id.div_const ε)))
    have hgb : ∀ s : ℝ, |ε⁻¹ * ψ (s / ε)| ≤ ε⁻¹ * Cψ := by
      intro s
      rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
      gcongr
      exact hCψ (s / ε)
    have hgs : HasCompactSupport (fun s : ℝ => ε⁻¹ * ψ (s / ε)) := by
      have : HasCompactSupport (fun s : ℝ => ψ (s / ε)) := by
        have h := hψ.2.comp_homeomorph (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero hε.ne'))
        have e : (fun s : ℝ => ψ (s / ε)) = ψ ∘ (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero hε.ne')) := by
          ext s; simp [div_eq_mul_inv]
        rw [e]; exact h
      exact this.mul_left
    unfold lapPair
    congr 1
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    dsimp only
    rw [testLaplace_conv hgm hgb hgs hφ, integral_exp_mul_dilate ψ hε]
  have hFc : Continuous (fun t : ℝ => F (((1 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    hF.1.continuousOn.comp_continuous (by fun_prop) (fun t => by simp)
  have hΛφc : Continuous (fun t : ℝ => testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    (testLaplaceEntire φ hφ).continuous.comp (by fun_prop)
  have hΛψc : ∀ ε : ℝ, Continuous (fun t : ℝ =>
      testLaplace ψ ((ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I))) :=
    fun ε => (testLaplaceEntire ψ hψ).continuous.comp (by fun_prop)
  have hint := lapPairIntegrable F hF φ hφ 1 one_pos
  have hlim : Tendsto (fun ε : ℝ => ∫ t : ℝ, F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
      (testLaplace ψ ((ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I)) *
        testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
        testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => Real.exp B * (∫ v : ℝ, |ψ v|) *
        ‖F (((1 : ℝ) : ℂ) + (t : ℂ) * I) * testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)‖)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall (fun ε => (hFc.mul ((hΛψc ε).mul hΛφc)).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      refine ae_of_all _ (fun t => ?_)
      have hre : ((ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I)).re = ε := by simp
      have h1 := LaplacePair.norm_testLaplace_le hψ hB
        (z := (ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I)) (by rw [hre]; exact hε.1.le)
      rw [hre] at h1
      have h2 : Real.exp (ε * B) ≤ Real.exp B := Real.exp_le_exp.2 (by nlinarith [hε.2])
      have hI0 : 0 ≤ ∫ v : ℝ, |ψ v| := integral_nonneg (fun v => abs_nonneg _)
      calc ‖F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
            (testLaplace ψ ((ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I)) *
              testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I))‖
          = ‖testLaplace ψ ((ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I))‖ *
            ‖F (((1 : ℝ) : ℂ) + (t : ℂ) * I) * testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
            rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ (Real.exp B * (∫ v : ℝ, |ψ v|)) *
            ‖F (((1 : ℝ) : ℂ) + (t : ℂ) * I) * testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
            gcongr
            exact h1.trans (by gcongr)
    · exact hint.norm.const_mul _
    · refine ae_of_all _ (fun t => ?_)
      have h := ((testLaplaceEntire ψ hψ).continuous.comp
        (by fun_prop : Continuous (fun ε : ℝ => (ε : ℂ) * (((1 : ℝ) : ℂ) + (t : ℂ) * I)))).tendsto 0
      have h' := h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simp only [Function.comp, Complex.ofReal_zero, zero_mul, hΛψ0] at h'
      have h3 := (h'.mul_const (testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I))).const_mul
        (F (((1 : ℝ) : ℂ) + (t : ℂ) * I))
      simpa using h3
  have hgoal : lapPair F 1 φ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, F (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
      testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I) := rfl
  rw [hgoal]
  refine (hlim.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hform ε hε).symm

/-- **Round 4a, block C.** The pairing commutes with integrating translates. -/
theorem pairingIntegralSwap : PairingIntegralSwap := by
  intro F hF ψ h hψ hhm hC hhs
  obtain ⟨C, hC⟩ := hC
  obtain ⟨ψr, hψrdef⟩ : ∃ ψr : ℝ → ℝ, ψr = fun w : ℝ => ψ (-w) := ⟨_, rfl⟩
  have hψr : IsTest ψr := by
    have := (testClosure ψ hψ).2.2.1 0
    rw [hψrdef]
    simpa using this
  have hT : (fun v : ℝ => ∫ t : ℝ, h t * ψ (t - v)) = fun v : ℝ => ∫ t : ℝ, h t * ψr (v - t) := by
    ext v
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    rw [hψrdef]
    simp only [neg_sub]
  refine ⟨?_, ?_⟩
  · rw [hT]; exact isTest_conv hhm.aestronglyMeasurable hC hhs hψr
  -- the Laplace transforms
  have hΛt : ∀ (t : ℝ) (z : ℂ), testLaplace (fun v : ℝ => ψ (t - v)) z =
      Complex.exp ((t : ℂ) * z) * testLaplace ψr z := by
    intro t z
    have e : (fun v : ℝ => ψ (t - v)) = fun v : ℝ => ψr (v + (-t)) := by
      ext v; rw [hψrdef]; congr 1; ring
    rw [e, LaplaceFunction.testLaplace_translate]
    congr 2
    push_cast; ring
  have hΛT : ∀ z : ℂ, testLaplace (fun v : ℝ => ∫ t : ℝ, h t * ψ (t - v)) z =
      (∫ t : ℝ, Complex.exp (z * (t : ℂ)) * (h t : ℂ)) * testLaplace ψr z := by
    intro z; rw [hT]; exact testLaplace_conv hhm hC hhs hψr z
  -- integrability on `ℝ²`
  obtain ⟨R, hR⟩ := hhs.isCompact.isBounded.subset_closedBall 0
  have hhe : Integrable (fun t : ℝ => h t * Real.exp t) volume := by
    refine integrable_of_bdd_compact (hhm.mul Real.continuous_exp.measurable).aestronglyMeasurable
      (C := C * Real.exp R) (fun t => ?_) hhs.mul_right
    by_cases ht : h t = 0
    · rw [ht, zero_mul, abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hC t)) (Real.exp_pos _).le
    · have htR : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport _ ht)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at htR
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hC t) (Real.exp_le_exp.2 ((le_abs_self t).trans htR))
        (Real.exp_pos _).le ((abs_nonneg _).trans (hC t))
  have hFΛ := lapPairIntegrable F hF ψr hψr 1 one_pos
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℝ → ℝ → ℂ, Kf = fun (t s : ℝ) => (h t : ℂ) *
      (F (((1 : ℝ) : ℂ) + (s : ℂ) * I) * (Complex.exp ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)) *
        testLaplace ψr (((1 : ℝ) : ℂ) + (s : ℂ) * I))) := ⟨_, rfl⟩
  have hFc : Continuous (fun s : ℝ => F (((1 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    hF.1.continuousOn.comp_continuous (by fun_prop) (fun s => by simp)
  have hΛc : Continuous (fun s : ℝ => testLaplace ψr (((1 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    (testLaplaceEntire ψr hψr).continuous.comp (by fun_prop)
  have hK : Integrable (Function.uncurry Kf) (volume.prod volume) := by
    refine (hhe.norm.mul_prod hFΛ.norm).mono' ?_ (ae_of_all _ (fun p => le_of_eq ?_))
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((h p.1 : ℝ) : ℂ)) (volume.prod volume) :=
        ((Complex.continuous_ofReal.measurable.comp hhm).comp measurable_fst).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          F (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) * (Complex.exp ((p.1 : ℂ) *
            (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) *
              testLaplace ψr (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I))) (volume.prod volume) := by
        have hc : Continuous (fun p : ℝ × ℝ =>
            F (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) * (Complex.exp ((p.1 : ℂ) *
              (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) *
                testLaplace ψr (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I))) :=
          (hFc.comp continuous_snd).mul ((by fun_prop : Continuous (fun p : ℝ × ℝ =>
            Complex.exp ((p.1 : ℂ) * (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)))).mul
              (hΛc.comp continuous_snd))
        exact hc.aestronglyMeasurable
      have := h1.mul h2
      rw [hKf]
      exact this
    · obtain ⟨t, s⟩ := p
      simp only [Function.uncurry_apply_pair, hKf]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
        Real.norm_eq_abs, Real.norm_eq_abs (Real.exp t), abs_of_pos (Real.exp_pos t)]
      have hre : ((t : ℂ) * (((1 : ℝ) : ℂ) + (s : ℂ) * I)).re = t := by simp
      rw [hre]
      ring
  -- the computation
  calc ∫ t : ℝ, (h t : ℂ) * lapPair F 1 (fun v : ℝ => ψ (t - v))
      = ∫ t : ℝ, (1 / (2 * π) : ℂ) * ∫ s : ℝ, Kf t s := by
        refine integral_congr_ae (ae_of_all _ (fun t => ?_))
        dsimp only
        unfold lapPair
        simp_rw [hΛt t]
        rw [← mul_assoc, mul_comm (h t : ℂ), mul_assoc, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ (fun s => ?_))
        rw [hKf]
    _ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, ∫ s : ℝ, Kf t s := integral_const_mul _ _
    _ = (1 / (2 * π) : ℂ) * ∫ s : ℝ, ∫ t : ℝ, Kf t s := by rw [integral_integral_swap hK]
    _ = lapPair F 1 (fun v : ℝ => ∫ t : ℝ, h t * ψ (t - v)) := by
        unfold lapPair
        congr 1
        refine integral_congr_ae (ae_of_all _ (fun s => ?_))
        dsimp only
        rw [hΛT, hKf]
        dsimp only
        rw [← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ (fun t => ?_))
        dsimp only
        ring_nf


/-- **Round 4a, block C.** `L²` representatives pass through nonzero polynomials. -/
theorem l2RepPoly : L2RepPoly := by
  suffices key : ∀ (d : ℕ) (P : Polynomial ℂ), P.natDegree = d → P ≠ 0 →
      ∀ G : ℂ → ℂ, LaplaceAdmissible G → ∀ δ δ' : ℝ, 0 < δ' → δ' < δ →
        HasL2RepOn (fun z : ℂ => P.eval z * G z) (-δ) δ → HasL2RepOn G (-δ') δ' by
    intro F hF P hP δ δ' hδ' hδδ' hL2
    exact key _ P rfl hP F hF δ δ' hδ' hδδ' hL2
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P hPd hP G hG δ δ' hδ' hδδ' hL2
    by_cases hd : d = 0
    · have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hPd ▸ hd)
      have ha : P.coeff 0 ≠ 0 := by
        intro h0; apply hP; rw [hPc, h0, Polynomial.C_0]
      have ha0 : 0 < ‖P.coeff 0‖ := norm_pos_iff.2 ha
      obtain ⟨M, hM⟩ := hL2
      refine ⟨M / ‖P.coeff 0‖, fun φ hφ hφs => ?_⟩
      have hφs' : tsupport φ ⊆ Ioo (-δ) δ := hφs.trans (Ioo_subset_Ioo (by linarith) (by linarith))
      have h1 := hM φ hφ hφs'
      have h2 : lapPair (fun z : ℂ => P.eval z * G z) 1 φ = P.coeff 0 * lapPair G 1 φ := by
        have e : (fun z : ℂ => P.eval z * G z) = fun z : ℂ => P.coeff 0 * G z := by
          ext z
          conv_lhs => rw [hPc]
          rw [Polynomial.eval_C]
        rw [e]
        unfold lapPair
        simp only [mul_assoc, integral_const_mul]
        ring
      rw [h2, norm_mul] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
      linarith
    · have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
      obtain ⟨lam, hlam⟩ := Complex.exists_root hdeg
      have hPQ := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hlam
      obtain ⟨Q, hQdef⟩ : ∃ Q : Polynomial ℂ, Q = P /ₘ (Polynomial.X - Polynomial.C lam) :=
        ⟨_, rfl⟩
      rw [← hQdef] at hPQ
      have hQ0 : Q ≠ 0 := by
        intro h; rw [h, mul_zero] at hPQ; exact hP hPQ.symm
      have hQd : Q.natDegree < d := by
        rw [hQdef, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C lam),
          Polynomial.natDegree_X_sub_C]
        omega
      have hQG := admissible_poly_mul Q hG
      have step : HasL2RepOn (fun z : ℂ => Q.eval z * G z) (-((δ + δ') / 2)) ((δ + δ') / 2) := by
        refine l2Rep_linear_step (δ := δ) hQG lam (by linarith) (by linarith) ?_
        have e : (fun z : ℂ => (z - lam) * (Q.eval z * G z)) = fun z : ℂ => P.eval z * G z := by
          ext z
          rw [← hPQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          ring
        rw [e]
        exact hL2
      exact ih _ hQd Q rfl hQ0 G hG ((δ + δ') / 2) δ' hδ' (by linarith) step


/-- All six block-C targets of round 4a. -/
theorem PairingTools.blockC :
    PrimitiveRep ∧ ValueFromL2Rep ∧ L2RepPoly ∧ MollifierPairing ∧ PairingIntegralSwap ∧
      PositiveBounded :=
  ⟨primitiveRep, valueFromL2Rep, l2RepPoly, mollifierPairing, pairingIntegralSwap,
    positiveBounded⟩

end

end LocalSigns
