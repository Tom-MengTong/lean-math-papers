import LocalSigns.Interfaces2

/-!
# Support and causality of the pairing; polynomial growth from square integrability

Stage 2 of the formalization of the paper, Lemma 5.2. Results:

* `lapPairSupport (hdec : TestLaplaceDecay) (hind : LapPairContourIndep) : LapPairSupport`.
  `tsupport φ` is compact inside `(-∞, b)`, so it lies in `(-∞, B]` with `δ = b - B > 0`. On a line
  `Re z = σ ≥ η`, with `N` the growth exponent of `e^{bz} F` on `Re z ≥ η` and `k = N + 2` in
  `TestLaplaceDecay`, `|F Λ_φ| ≤ C₁ C₂ e^{-σδ} (1 + |z|)^{-2} ≤ C₁ C₂ e^{-σδ} (1 + t²)⁻¹`. So the
  pairing on the line `σ` is `O(e^{-σδ})`; by contour independence it equals the pairing on the
  line `η`, which is therefore `0` (let `σ → ∞`).
* `lapPairCausal`: the case `b = 0`.
* `polyGrowthOfL2 : PolyGrowthOfL2`. For `Re z₀ ≥ η` and `r = η/2` the closed disc
  `|w - z₀| ≤ r` lies in `Re w ≥ η/2`. The area mean value property
  (`LaplaceSupport.integral_ball_eq_center`) gives `V F(z₀) = ∫_{|w-z₀|<r} F` with
  `V = vol(ball 0 r) > 0` (its value `π r²` is not needed). On the disc,
  `|F| ≤ 1 + |F|² ≤ 1 + (1 + |z₀| + r)^M |F|² (1 + |w|)^{-M}`, so
  `|F(z₀)| ≤ 1 + (1 + r)^M (1 + |z₀|)^M I / V`, where `I` is the integral of
  `|F|² (1 + |w|)^{-M}` over `Re w ≥ η/2`.

The area mean value property is proved by averaging over rotations: for each `α`, rotation by
`e^{iα}` preserves the disc and Lebesgue measure (`LinearIsometryEquiv.measurePreserving`); for each
`w` in the disc, the circle mean value property (`DiffContOnCl.circleAverage`) applied to
`ζ ↦ G(ζ w)` gives `∫_0^{2π} G(e^{iα} w) dα = 2π G(0)`; Fubini on `[0, 2π] × disc` combines the
two. Polar coordinates are not needed.

Helper declarations are in the namespace `LocalSigns.LaplaceSupport`.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal

noncomputable section

namespace LaplaceSupport

/-- A compact subset of `(-∞, b)` lies in `(-∞, B]` for some `B < b`. -/
theorem exists_lt_subset_Iic {K : Set ℝ} (hK : IsCompact K) {b : ℝ} (hKb : K ⊆ Iio b) :
    ∃ B : ℝ, B < b ∧ K ⊆ Iic B := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨b - 1, by linarith, by simp [h]⟩
  · obtain ⟨x, hxK, hx⟩ := hK.exists_isGreatest h
    exact ⟨x, hKb hxK, fun (y : ℝ) (hy : y ∈ K) => hx hy⟩

/-- The mean value property on the circle through `w`, written with rotations:
`∫_0^{2π} G(e^{iα} w) dα = 2π G(0)` for `w ∈ ball 0 r`. -/
theorem integral_rot_eq {G : ℂ → ℂ} {r : ℝ} (hG : DifferentiableOn ℂ G (closedBall 0 r))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    ∫ (α : ℝ) in (0 : ℝ)..2 * π, G (Complex.exp ((α : ℂ) * I) * w) = (2 * π : ℝ) • G 0 := by
  have hdiff : DiffContOnCl ℂ (fun ζ : ℂ => G (ζ * w)) (ball (0 : ℂ) |1|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
    refine hG.comp (differentiableOn_id.mul_const w) ?_
    intro ζ hζ
    rw [mem_closedBall, dist_zero_right] at hζ ⊢
    rw [mem_ball, dist_zero_right] at hw
    simp only [norm_mul]
    nlinarith [norm_nonneg w, norm_nonneg ζ]
  have h := hdiff.circleAverage
  rw [circleAverage_def] at h
  simp only [circleMap, zero_add, ofReal_one, one_mul, zero_mul] at h
  rw [← h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Rotations preserve integrals over discs centred at `0`. -/
theorem setIntegral_ball_rot (G : ℂ → ℂ) (r : ℝ) (α : ℝ) :
    ∫ (w : ℂ) in ball (0 : ℂ) r, G (Complex.exp ((α : ℂ) * I) * w) =
      ∫ (w : ℂ) in ball (0 : ℂ) r, G w := by
  have hmp : MeasurePreserving (rotation (Circle.exp α)) volume volume :=
    (rotation (Circle.exp α)).measurePreserving
  have hemb : MeasurableEmbedding (rotation (Circle.exp α)) :=
    (rotation (Circle.exp α)).toHomeomorph.measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb G (ball 0 r)
  have hpre : (rotation (Circle.exp α)) ⁻¹' ball (0 : ℂ) r = ball 0 r := by
    ext w
    simp only [mem_preimage, rotation_apply, mem_ball, dist_zero_right, norm_mul, Circle.norm_coe,
      one_mul]
  rw [hpre] at h
  simpa [rotation_apply, Circle.coe_exp] using h

/-- The area mean value property at the centre `0`: `∫_{|w| < r} G = vol(ball 0 r) G(0)`. -/
theorem integral_ball_eq {G : ℂ → ℂ} {r : ℝ} (hG : DifferentiableOn ℂ G (closedBall 0 r)) :
    ∫ (w : ℂ) in ball (0 : ℂ) r, G w = volume.real (ball (0 : ℂ) r) • G 0 := by
  set H : ℝ → ℂ → ℂ := fun (α : ℝ) (w : ℂ) => G (Complex.exp ((α : ℂ) * I) * w) with hH
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (ball (0 : ℂ) r))) := by
    rw [Measure.prod_restrict]
    have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r) :=
      isCompact_Icc.prod (isCompact_closedBall 0 r)
    have hc : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r) := by
      refine hG.continuousOn.comp (by fun_prop) ?_
      rintro ⟨α, w⟩ ⟨-, hw⟩
      simp only [mem_closedBall, dist_zero_right] at hw ⊢
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hw
    exact (hc.integrableOn_compact hK).mono_set
      (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have hswap := integral_integral_swap hint
  have hL : ∫ (α : ℝ) in Ioc 0 (2 * π), ∫ (w : ℂ) in ball (0 : ℂ) r, H α w =
      (2 * π : ℝ) • ∫ (w : ℂ) in ball (0 : ℂ) r, G w := by
    simp only [hH, setIntegral_ball_rot]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero]
  have hR : ∫ (w : ℂ) in ball (0 : ℂ) r, ∫ (α : ℝ) in Ioc 0 (2 * π), H α w =
      ∫ (w : ℂ) in ball (0 : ℂ) r, (2 * π : ℝ) • G 0 := by
    refine setIntegral_congr_fun measurableSet_ball (fun (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) => ?_)
    simp only [hH]
    rw [← intervalIntegral.integral_of_le (by positivity)]
    exact integral_rot_eq hG hw
  rw [hL, hR, setIntegral_const, smul_comm] at hswap
  exact smul_right_injective ℂ (by positivity : (2 * π : ℝ) ≠ 0) hswap

/-- The area mean value property: `∫_{|w - z₀| < r} F = vol(ball 0 r) F(z₀)` for `F` complex
differentiable on the closed disc. -/
theorem integral_ball_eq_center {F : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (closedBall z₀ r)) :
    ∫ (w : ℂ) in ball z₀ r, F w = volume.real (ball (0 : ℂ) r) • F z₀ := by
  have hG : DifferentiableOn ℂ (fun w : ℂ => F (z₀ + w)) (closedBall 0 r) := by
    refine hF.comp (differentiableOn_const _ |>.add differentiableOn_id) ?_
    intro w hw
    simpa [mem_closedBall, dist_eq_norm] using hw
  have h := integral_ball_eq hG
  simp only [add_zero] at h
  rw [← h]
  have hmp := measurePreserving_add_left (volume : Measure ℂ) z₀
  have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft z₀) F (ball z₀ r)
  have hpre : (fun x : ℂ => z₀ + x) ⁻¹' ball z₀ r = ball 0 r := by
    ext w
    simp [dist_eq_norm]
  rw [hpre] at h2
  exact h2.symm

end LaplaceSupport

/-! ## Support and causality -/

theorem lapPairSupport (hdec : TestLaplaceDecay) (hind : LapPairContourIndep) :
    LapPairSupport := by
  intro F hF b hFb φ hφ hsupp η hη
  obtain ⟨B, hBb, hB⟩ := LaplaceSupport.exists_lt_subset_Iic hφ.2 hsupp
  obtain ⟨C₁, N, hC₁⟩ := hFb η hη
  obtain ⟨C₂, hC₂⟩ := hdec φ hφ B hB (N + 2)
  set δ : ℝ := b - B with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  -- the constants are nonnegative
  have hC₁0 : 0 ≤ C₁ := by
    have h := (norm_nonneg _).trans (hC₁ (η : ℂ) (by simp))
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hC₂0 : 0 ≤ C₂ := by
    have h := (norm_nonneg _).trans (hC₂ 0 (by simp))
    simpa using h
  -- pointwise bound on the line `Re z = σ ≥ η`
  have hpt : ∀ σ : ℝ, η ≤ σ → ∀ t : ℝ,
      ‖F ((σ : ℂ) + (t : ℂ) * I) * testLaplace φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * C₂ * Real.exp (-(σ * δ)) * (1 + t ^ 2)⁻¹ := by
    intro σ hσ t
    set z : ℂ := (σ : ℂ) + (t : ℂ) * I with hz
    have hzre : z.re = σ := by simp [hz]
    have hzim : z.im = t := by simp [hz]
    have hP : 0 < 1 + ‖z‖ := by positivity
    have h1 := hC₁ z (by rw [hzre]; exact hσ)
    have h2 := hC₂ z (by rw [hzre]; linarith)
    have hnexp : ‖Complex.exp ((b : ℂ) * z)‖ = Real.exp (b * σ) := by
      rw [Complex.norm_exp]; simp [hz]
    rw [norm_mul, hnexp] at h1
    have hFz : ‖F z‖ ≤ Real.exp (-(b * σ)) * (C₁ * (1 + ‖z‖) ^ N) := by
      rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
      exact h1
    have ht : 1 + t ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      have : |t| ≤ ‖z‖ := by rw [← hzim]; exact Complex.abs_im_le_norm z
      nlinarith [abs_nonneg t, sq_abs t]
    have hexp : Real.exp (-(b * σ)) * Real.exp (z.re * B) = Real.exp (-(σ * δ)) := by
      rw [← Real.exp_add, hzre, hδ_def]; congr 1; ring
    calc ‖F z * testLaplace φ z‖ = ‖F z‖ * ‖testLaplace φ z‖ := norm_mul _ _
      _ ≤ (Real.exp (-(b * σ)) * (C₁ * (1 + ‖z‖) ^ N)) *
            (C₂ * Real.exp (z.re * B) / (1 + ‖z‖) ^ (N + 2)) :=
          mul_le_mul hFz h2 (norm_nonneg _) ((norm_nonneg _).trans hFz)
      _ = C₁ * C₂ * (Real.exp (-(b * σ)) * Real.exp (z.re * B)) / (1 + ‖z‖) ^ 2 := by
          rw [pow_add]; field_simp
      _ = C₁ * C₂ * Real.exp (-(σ * δ)) / (1 + ‖z‖) ^ 2 := by rw [hexp]
      _ ≤ C₁ * C₂ * Real.exp (-(σ * δ)) / (1 + t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) ht
      _ = C₁ * C₂ * Real.exp (-(σ * δ)) * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  set c : ℂ := (1 / (2 * π) : ℂ) with hc
  set J : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹ with hJ
  -- the pairing on the line `Re z = σ` is `O(e^{-σδ})`
  have hbound : ∀ σ : ℝ, η ≤ σ →
      ‖lapPair F σ φ‖ ≤ ‖c‖ * (C₁ * C₂ * Real.exp (-(σ * δ)) * J) := by
    intro σ hσ
    rw [lapPair, norm_mul]
    gcongr
    calc ‖∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I) * testLaplace φ ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ, C₁ * C₂ * Real.exp (-(σ * δ)) * (1 + t ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall (hpt σ hσ))
      _ = C₁ * C₂ * Real.exp (-(σ * δ)) * J := by rw [integral_const_mul]
  have hE : Tendsto (fun σ : ℝ => Real.exp (-(σ * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)
  have hT : Tendsto (fun σ : ℝ => ‖c‖ * (C₁ * C₂ * Real.exp (-(σ * δ)) * J)) atTop (𝓝 0) := by
    have h := hE.const_mul (‖c‖ * (C₁ * C₂) * J)
    rw [mul_zero] at h
    refine h.congr (fun (σ : ℝ) => ?_)
    ring
  -- contour independence moves the line `η` to `σ → ∞`
  have h0 : ‖lapPair F η φ‖ ≤ 0 := by
    refine ge_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop η] with σ hσ
    rw [hind F hF φ hφ η σ hη (by linarith)]
    exact hbound σ hσ
  exact norm_le_zero_iff.mp h0

theorem lapPairCausal (hdec : TestLaplaceDecay) (hind : LapPairContourIndep) :
    LapPairCausal := by
  intro F hF φ hφ hsupp η hη
  refine lapPairSupport hdec hind F hF 0 (fun (η' : ℝ) (hη' : 0 < η') => ?_) φ hφ hsupp η hη
  simpa using hF.2 η' hη'

/-! ## Polynomial growth from weighted square integrability -/

theorem polyGrowthOfL2 : PolyGrowthOfL2 := by
  intro F hF hL2
  refine ⟨hF, fun (η : ℝ) (hη : 0 < η) => ?_⟩
  obtain ⟨M, hM⟩ := hL2 (η / 2) (by linarith)
  set r : ℝ := η / 2 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  set S : Set ℂ := {z : ℂ | η / 2 ≤ z.re} with hS
  set I0 : ℝ := ∫ (z : ℂ) in S, ‖F z‖ ^ (2 : ℕ) / (1 + ‖z‖) ^ M with hI0_def
  set V : ℝ := volume.real (ball (0 : ℂ) r) with hV_def
  have hV : 0 < V := by
    rw [hV_def, Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hI0 : 0 ≤ I0 := integral_nonneg (fun (z : ℂ) => by positivity)
  refine ⟨1 + (1 + r) ^ M * I0 / V, M, fun (z₀ : ℂ) (hz₀ : η ≤ z₀.re) => ?_⟩
  -- the closed disc of radius `r = η/2` about `z₀` lies in `S`, hence in `Re z > 0`
  have hball : closedBall z₀ r ⊆ S := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - z₀)
    rw [sub_re] at h1
    have h2 := (abs_le.mp (h1.trans hw)).1
    show η / 2 ≤ w.re
    linarith
  have hdom : closedBall z₀ r ⊆ {z : ℂ | 0 < z.re} := fun (w : ℂ) (hw : w ∈ closedBall z₀ r) =>
    lt_of_lt_of_le (by linarith : (0 : ℝ) < η / 2) (hball hw)
  have hmean := LaplaceSupport.integral_ball_eq_center (hF.mono hdom)
  -- pointwise bound on the disc
  set K : ℝ := (1 + ‖z₀‖ + r) ^ M with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hpt : ∀ w : ℂ, w ∈ ball z₀ r → ‖F w‖ ≤ 1 + K * (‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M) := by
    intro w hw
    have hw' : ‖w‖ ≤ ‖z₀‖ + r := by
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_le_norm_add_norm_sub' w z₀
      linarith
    have h1 : ‖F w‖ ≤ 1 + ‖F w‖ ^ 2 := by nlinarith [sq_nonneg (‖F w‖ - 1)]
    have h2 : ‖F w‖ ^ 2 ≤ K * (‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M) := by
      have hP : 0 < (1 + ‖w‖) ^ M := by positivity
      rw [mul_div_assoc', le_div_iff₀ hP, hK]
      have : (1 + ‖w‖) ^ M ≤ (1 + ‖z₀‖ + r) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith) M
      nlinarith [sq_nonneg ‖F w‖]
    linarith
  have hintB : IntegrableOn (fun z : ℂ => ‖F z‖ ^ (2 : ℕ) / (1 + ‖z‖) ^ M) (ball z₀ r) volume :=
    hM.mono_set (ball_subset_closedBall.trans hball)
  have hint1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball z₀ r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hle : ‖∫ (w : ℂ) in ball z₀ r, F w‖ ≤
      ∫ (w : ℂ) in ball z₀ r, (1 + K * (‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M)) :=
    norm_integral_le_of_norm_le (hint1.add (hintB.const_mul K))
      (ae_restrict_of_forall_mem measurableSet_ball hpt)
  have hle2 : ∫ (w : ℂ) in ball z₀ r, ‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M ≤ I0 :=
    setIntegral_mono_set hM
      (Eventually.of_forall fun (z : ℂ) => by simp only [Pi.zero_apply]; positivity)
      (Eventually.of_forall fun (z : ℂ) (hz : z ∈ ball z₀ r) => ball_subset_closedBall.trans hball hz)
  have heq : ∫ (w : ℂ) in ball z₀ r, (1 + K * (‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M)) =
      V + K * ∫ (w : ℂ) in ball z₀ r, ‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M := by
    rw [integral_add hint1 (hintB.const_mul K), setIntegral_const, integral_const_mul,
      Measure.real_def, Measure.addHaar_ball_center, hV_def, Measure.real_def, smul_eq_mul, mul_one]
  rw [hmean, norm_smul, heq, Real.norm_of_nonneg hV.le] at hle
  -- `V ‖F z₀‖ ≤ V + K I0`, and `K ≤ (1 + r)^M (1 + ‖z₀‖)^M`
  have hKI : K * ∫ (w : ℂ) in ball z₀ r, ‖F w‖ ^ (2 : ℕ) / (1 + ‖w‖) ^ M ≤ K * I0 :=
    mul_le_mul_of_nonneg_left hle2 hK0
  have hK' : K ≤ (1 + r) ^ M * (1 + ‖z₀‖) ^ M := by
    rw [hK, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z₀]) M
  have hone : 1 ≤ (1 + ‖z₀‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg z₀])
  have hx : ‖F z₀‖ ≤ 1 + K * I0 / V := by
    rw [one_add_div hV.ne', le_div_iff₀ hV]
    linarith
  calc ‖F z₀‖ ≤ 1 + K * I0 / V := hx
    _ ≤ 1 + (1 + r) ^ M * (1 + ‖z₀‖) ^ M * I0 / V := by
        gcongr
    _ ≤ (1 + ‖z₀‖) ^ M + (1 + r) ^ M * (1 + ‖z₀‖) ^ M * I0 / V := by linarith
    _ = (1 + (1 + r) ^ M * I0 / V) * (1 + ‖z₀‖) ^ M := by ring

end

end LocalSigns
