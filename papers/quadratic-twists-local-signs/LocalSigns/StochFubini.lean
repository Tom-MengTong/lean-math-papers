import LocalSigns.Interfaces4a

/-!
# Conditional Gaussian estimates for Lemma 6.3

The main ingredients are stochastic Fubini for deterministic integrands,
freezing the past, and a small-ball estimate for the remaining Gaussian variable.
-/

set_option autoImplicit false

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

/-! ## `Freezing` -/

/-- **`Freezing`**: `IndepFun` says
that the joint law is the product of the laws, and the measure of a measurable set under a
product measure is the integral of the measures of its sections. -/
theorem freezing : Freezing := by
  intro Ω _ μ _ E₁ E₂ _ _ Y Z hY hZ hYZ S hS
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hYZ
  have h1 : μ {x : Ω | (Y x, Z x) ∈ S} = (μ.map (fun x : Ω => (Y x, Z x))) S := by
    rw [Measure.map_apply (hY.prodMk hZ) hS]; rfl
  rw [h1, hmap, Measure.prod_apply hS]
  refine lintegral_congr fun (y : E₁) => ?_
  rw [Measure.map_apply hZ (measurable_prodMk_left hS)]
  rfl

/-! ## `GaussSmallBall` -/

namespace StochFubini

/-- The density bound: `P(B ∈ [a, b]) ≤ (b - a) / (√(2π) σ)` for `B ~ N(0, v)`, `v ≥ σ²`. -/
theorem gaussianReal_Icc_le (v : ℝ≥0) (σ : ℝ) (hσ : 0 < σ) (hv : σ ^ (2 : ℕ) ≤ (v : ℝ))
    (a b : ℝ) :
    gaussianReal 0 v (Icc a b) ≤ ENNReal.ofReal ((b - a) / (Real.sqrt (2 * π) * σ)) := by
  have hvpos : 0 < (v : ℝ) := lt_of_lt_of_le (by positivity) hv
  have hv0 : v ≠ 0 := by
    intro (h : v = 0)
    rw [h, NNReal.coe_zero] at hvpos
    exact lt_irrefl _ hvpos
  have hsq : Real.sqrt (2 * π) * σ ≤ Real.sqrt (2 * π * v) := by
    rw [Real.sqrt_mul (by positivity) (v : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [show σ = Real.sqrt (σ ^ (2 : ℕ)) from (Real.sqrt_sq hσ.le).symm]
    exact Real.sqrt_le_sqrt hv
  have hpos : 0 < Real.sqrt (2 * π) * σ := by positivity
  have hbound : ∀ x : ℝ, gaussianPDF 0 v x ≤ ENNReal.ofReal ((Real.sqrt (2 * π) * σ)⁻¹) := by
    intro (x : ℝ)
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have h2 : (Real.sqrt (2 * π * v))⁻¹ ≤ (Real.sqrt (2 * π) * σ)⁻¹ :=
      inv_anti₀ hpos hsq
    calc (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v))
        ≤ (Real.sqrt (2 * π * v))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt (2 * π) * σ)⁻¹ := by rw [mul_one]; exact h2
  rw [gaussianReal_apply 0 hv0]
  calc ∫⁻ x in Icc a b, gaussianPDF 0 v x
      ≤ ∫⁻ x in Icc a b, ENNReal.ofReal ((Real.sqrt (2 * π) * σ)⁻¹) :=
        lintegral_mono fun x : ℝ => hbound x
    _ = ENNReal.ofReal ((Real.sqrt (2 * π) * σ)⁻¹) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal ((b - a) / (Real.sqrt (2 * π) * σ)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), div_eq_mul_inv, mul_comm]

/-- On the event `∫ |m + B_t| dt ≤ M`, the set `{t : |m + B_t| ≤ 2M/A}` has measure at least
`A/2` (Markov in `t`). -/
theorem half_measure_of_lintegral_le (f : ℝ → ℝ) (hf : Measurable f) (s₀ s₁ M : ℝ)
    (hs : s₀ < s₁) (hM : 0 < M)
    (hle : ∫⁻ t in Icc s₀ s₁, (‖f t‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M) :
    ENNReal.ofReal ((s₁ - s₀) / 2) ≤
      volume.restrict (Icc s₀ s₁) {t : ℝ | |f t| ≤ 2 * M / (s₁ - s₀)} := by
  set A : ℝ := s₁ - s₀ with hA_def
  have hA : 0 < A := by rw [hA_def]; linarith
  set c : ℝ := 2 * M / A with hc_def
  have hc : 0 < c := by positivity
  set ν : Measure ℝ := volume.restrict (Icc s₀ s₁) with hν_def
  have hfm : AEMeasurable (fun t : ℝ => (‖f t‖₊ : ℝ≥0∞)) ν :=
    (measurable_coe_nnreal_ennreal.comp (measurable_nnNorm.comp hf)).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal c)
  have hbig : ν {t : ℝ | ENNReal.ofReal c ≤ (‖f t‖₊ : ℝ≥0∞)} ≤ ENNReal.ofReal (A / 2) := by
    have hcM : ENNReal.ofReal c * ENNReal.ofReal (A / 2) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hc.le]
      congr 1
      rw [hc_def]
      field_simp
    have h1 : ENNReal.ofReal c * ν {t : ℝ | ENNReal.ofReal c ≤ (‖f t‖₊ : ℝ≥0∞)} ≤
        ENNReal.ofReal c * ENNReal.ofReal (A / 2) := by
      rw [hcM]
      exact hmarkov.trans hle
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top).1 h1
  have huniv : ν univ = ENNReal.ofReal A := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have hcover : (univ : Set ℝ) ⊆ {t : ℝ | |f t| ≤ c} ∪
      {t : ℝ | ENNReal.ofReal c ≤ (‖f t‖₊ : ℝ≥0∞)} := by
    intro (t : ℝ) _
    rcases le_or_gt (|f t|) c with h | h
    · exact Or.inl h
    · right
      show ENNReal.ofReal c ≤ (‖f t‖₊ : ℝ≥0∞)
      rw [← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal h.le
  have h2 : ENNReal.ofReal A ≤ ν {t : ℝ | |f t| ≤ c} + ENNReal.ofReal (A / 2) := by
    rw [← huniv]
    calc ν univ ≤ ν ({t : ℝ | |f t| ≤ c} ∪ {t : ℝ | ENNReal.ofReal c ≤ (‖f t‖₊ : ℝ≥0∞)}) :=
          measure_mono hcover
      _ ≤ ν {t : ℝ | |f t| ≤ c} + ν {t : ℝ | ENNReal.ofReal c ≤ (‖f t‖₊ : ℝ≥0∞)} :=
          measure_union_le _ _
      _ ≤ ν {t : ℝ | |f t| ≤ c} + ENNReal.ofReal (A / 2) := add_le_add le_rfl hbig
  have hsplit : ENNReal.ofReal A = ENNReal.ofReal (A / 2) + ENNReal.ofReal (A / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsplit] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

/-- `GaussSmallBall` for `M > 0`: Markov in `t`, Tonelli, and the density bound. -/
theorem gaussSmallBall_pos (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ℝ → Ω → ℝ) (mean : ℝ → ℝ) (v : ℝ → ℝ≥0) (σ s₀ s₁ M : ℝ)
    (hσ : 0 < σ) (hs : s₀ < s₁) (hM : 0 < M) (hB : Measurable (fun p : Ω × ℝ => B p.2 p.1))
    (hmean : Measurable mean)
    (hlaw : ∀ t ∈ Icc s₀ s₁, HasLaw (B t) (gaussianReal 0 (v t)) μ ∧ σ ^ (2 : ℕ) ≤ (v t : ℝ)) :
    μ {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M} ≤
      ENNReal.ofReal (8 * M / ((s₁ - s₀) * Real.sqrt (2 * π) * σ)) := by
  set A : ℝ := s₁ - s₀ with hA_def
  have hA : 0 < A := by rw [hA_def]; linarith
  set c : ℝ := 2 * M / A with hc_def
  have hc : 0 < c := by positivity
  set ν : Measure ℝ := volume.restrict (Icc s₀ s₁) with hν_def
  set S : Set (Ω × ℝ) := {p : Ω × ℝ | |mean p.2 + B p.2 p.1| ≤ c} with hS_def
  have hS : MeasurableSet S :=
    measurableSet_le ((hmean.comp measurable_snd).add hB).abs measurable_const
  -- the event is contained in `{1 ≤ F}`
  set F : Ω → ℝ≥0∞ := fun x : Ω => ENNReal.ofReal (2 / A) * ν (Prod.mk x ⁻¹' S) with hF_def
  have hFm : Measurable F := (measurable_measure_prodMk_left hS).const_mul _
  have hsub : {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M} ⊆
      {x : Ω | 1 ≤ F x} := by
    intro (x : Ω) hx
    have hfx : Measurable (fun t : ℝ => mean t + B t x) :=
      hmean.add (hB.comp (measurable_const.prodMk measurable_id))
    have h := half_measure_of_lintegral_le (fun t : ℝ => mean t + B t x) hfx s₀ s₁ M hs hM hx
    have hsec : Prod.mk x ⁻¹' S = {t : ℝ | |mean t + B t x| ≤ 2 * M / (s₁ - s₀)} := rfl
    show 1 ≤ ENNReal.ofReal (2 / A) * ν (Prod.mk x ⁻¹' S)
    rw [hsec]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 / A) * ENNReal.ofReal (A / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [show 2 / A * (A / 2) = 1 by field_simp]
          exact ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (2 / A) * ν {t : ℝ | |mean t + B t x| ≤ 2 * M / (s₁ - s₀)} :=
          mul_le_mul_right h _
  -- the section bound at each time
  have hpt : ∀ t ∈ Icc s₀ s₁, μ ((fun x : Ω => (x, t)) ⁻¹' S) ≤
      ENNReal.ofReal (2 * c / (Real.sqrt (2 * π) * σ)) := by
    intro (t : ℝ) (ht : t ∈ Icc s₀ s₁)
    obtain ⟨hlawt, hvt⟩ := hlaw t ht
    have hset : MeasurableSet {y : ℝ | |mean t + y| ≤ c} :=
      measurableSet_le (measurable_const.add measurable_id).abs measurable_const
    have h1 : μ ((fun x : Ω => (x, t)) ⁻¹' S) = gaussianReal 0 (v t) {y : ℝ | |mean t + y| ≤ c} :=
      hlawt.measure_eq (p := fun y : ℝ => |mean t + y| ≤ c) hset
    have h2 : {y : ℝ | |mean t + y| ≤ c} = Icc (-c - mean t) (c - mean t) := by
      ext (y : ℝ)
      simp only [mem_ofPred_eq, mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    rw [h1, h2]
    have h3 := gaussianReal_Icc_le (v t) σ hσ hvt (-c - mean t) (c - mean t)
    rw [show c - mean t - (-c - mean t) = 2 * c by ring] at h3
    exact h3
  calc μ {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M}
      ≤ μ {x : Ω | 1 ≤ F x} := measure_mono hsub
    _ = 1 * μ {x : Ω | 1 ≤ F x} := (one_mul _).symm
    _ ≤ ∫⁻ x : Ω, F x ∂μ := mul_meas_ge_le_lintegral₀ hFm.aemeasurable 1
    _ = ENNReal.ofReal (2 / A) * (μ.prod ν) S := by
        rw [hF_def, lintegral_const_mul _ (measurable_measure_prodMk_left hS),
          Measure.prod_apply hS]
    _ = ENNReal.ofReal (2 / A) * ∫⁻ t : ℝ, μ ((fun x : Ω => (x, t)) ⁻¹' S) ∂ν := by
        rw [Measure.prod_apply_symm hS]
    _ ≤ ENNReal.ofReal (2 / A) *
          ∫⁻ t in Icc s₀ s₁, ENNReal.ofReal (2 * c / (Real.sqrt (2 * π) * σ)) := by
        exact mul_le_mul_right (setLIntegral_mono measurable_const hpt) _
    _ = ENNReal.ofReal (2 / A) *
          (ENNReal.ofReal (2 * c / (Real.sqrt (2 * π) * σ)) * ENNReal.ofReal A) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal (8 * M / ((s₁ - s₀) * Real.sqrt (2 * π) * σ)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hc_def, ← hA_def]
        field_simp
        ring

end StochFubini

open StochFubini in
/-- **`GaussSmallBall`.** For `M > 0`: `gaussSmallBall_pos`. For `M ≤ 0` the right side is `0`,
and the event is contained in the event for every `r > 0`, whose probability is at most
`8r / ((s₁ - s₀) √(2π) σ)`. -/
theorem gaussSmallBall : GaussSmallBall := by
  intro Ω _ μ _ B mean v σ s₀ s₁ M hσ hs hB hmean hlaw
  rcases lt_or_ge 0 M with hM | hM
  · exact gaussSmallBall_pos Ω μ B mean v σ s₀ s₁ M hσ hs hM hB hmean hlaw
  · set C : ℝ := (s₁ - s₀) * Real.sqrt (2 * π) * σ with hC_def
    have hC : 0 < C := by
      have : 0 < s₁ - s₀ := by linarith
      positivity
    have hRHS : ENNReal.ofReal (8 * M / C) = 0 :=
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hC.le)
    rw [hRHS]
    refine ENNReal.le_of_forall_pos_le_add fun (ε : ℝ≥0) (hε : 0 < ε) _ => ?_
    have hr : 0 < (ε : ℝ) * C / 8 := by
      have : (0 : ℝ) < ε := hε
      positivity
    have hmono : {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M} ⊆
        {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal ((ε : ℝ) * C / 8)} := by
      intro (x : Ω) hx
      exact hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
    calc μ {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M}
        ≤ μ {x : Ω | ∫⁻ t in Icc s₀ s₁, (‖mean t + B t x‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal ((ε : ℝ) * C / 8)} := measure_mono hmono
      _ ≤ ENNReal.ofReal (8 * ((ε : ℝ) * C / 8) / C) :=
          gaussSmallBall_pos Ω μ B mean v σ s₀ s₁ _ hσ hs hr hB hmean hlaw
      _ = 0 + (ε : ℝ≥0∞) := by
          rw [zero_add, show 8 * ((ε : ℝ) * C / 8) / C = ε by field_simp]
          exact ENNReal.ofReal_coe_nnreal

/-! ## `StochFubiniDet` -/

namespace StochFubini

/-- Minkowski's integral inequality for `L²`, in lintegral form (Tonelli and Cauchy–Schwarz):
`∫ (∫ F(s,u) ds)² du ≤ (∫ (∫ F(s,u)² du)^{1/2} ds)²`. -/
theorem lintegral_sq_lintegral_le {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (ν : Measure S) (ρ : Measure U) [SFinite ν] [SFinite ρ] (F : S → U → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ u : U, (∫⁻ s : S, F s u ∂ν) ^ (2 : ℕ) ∂ρ ≤
      (∫⁻ s : S, (∫⁻ u : U, F s u ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) ∂ν) ^ (2 : ℕ) := by
  set N : S → ℝ≥0∞ := fun s : S => (∫⁻ u : U, F s u ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) with hN_def
  have hFs : ∀ u : U, Measurable (fun s : S => F s u) := fun u : U =>
    hF.comp (measurable_id.prodMk measurable_const)
  have hFu : ∀ s : S, Measurable (fun u : U => F s u) := fun s : S =>
    hF.comp (measurable_const.prodMk measurable_id)
  have hNm : Measurable N := by
    have h : Measurable (fun s : S => ∫⁻ u : U, F s u ^ (2 : ℕ) ∂ρ) :=
      Measurable.lintegral_prod_right (f := fun (s : S) (u : U) => F s u ^ (2 : ℕ))
        (hF.pow_const 2)
    exact h.pow_const _
  have h1 : ∀ u : U, (∫⁻ s : S, F s u ∂ν) ^ (2 : ℕ) =
      ∫⁻ s : S, ∫⁻ s' : S, F s u * F s' u ∂ν ∂ν := by
    intro (u : U)
    rw [sq, lintegral_lintegral_mul (hFs u).aemeasurable (hFs u).aemeasurable]
  have h2 : ∫⁻ u : U, ∫⁻ s : S, ∫⁻ s' : S, F s u * F s' u ∂ν ∂ν ∂ρ =
      ∫⁻ s : S, ∫⁻ s' : S, ∫⁻ u : U, F s u * F s' u ∂ρ ∂ν ∂ν := by
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun s : S => ?_
      rw [lintegral_lintegral_swap]
      exact ((hF.comp (measurable_const.prodMk measurable_fst)).mul
        (hF.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
    · refine Measurable.aemeasurable ?_
      exact Measurable.lintegral_prod_right'
        (f := fun p : (U × S) × S => F p.1.2 p.1.1 * F p.2 p.1.1)
        ((hF.comp (measurable_fst.snd.prodMk measurable_fst.fst)).mul
          (hF.comp (measurable_snd.prodMk measurable_fst.fst)))
  have h3 : ∀ s s' : S, ∫⁻ u : U, F s u * F s' u ∂ρ ≤ N s * N s' := by
    intro (s : S) (s' : S)
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
      (hFu s).aemeasurable (hFu s').aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h
    exact h
  calc ∫⁻ u : U, (∫⁻ s : S, F s u ∂ν) ^ (2 : ℕ) ∂ρ
      = ∫⁻ u : U, ∫⁻ s : S, ∫⁻ s' : S, F s u * F s' u ∂ν ∂ν ∂ρ := lintegral_congr h1
    _ = ∫⁻ s : S, ∫⁻ s' : S, ∫⁻ u : U, F s u * F s' u ∂ρ ∂ν ∂ν := h2
    _ ≤ ∫⁻ s : S, ∫⁻ s' : S, N s * N s' ∂ν ∂ν :=
        lintegral_mono fun s : S => lintegral_mono fun s' : S => h3 s s'
    _ = (∫⁻ s : S, N s ∂ν) ^ (2 : ℕ) := by
        rw [lintegral_lintegral_mul hNm.aemeasurable hNm.aemeasurable, sq]

/-- `L²` membership of `u ↦ ∫ f(s, u) ds` when `∫ ‖f(s, ·)‖₂ ds < ∞` (Minkowski). -/
theorem memLp_two_integral {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (ν : Measure S) (ρ : Measure U) [SFinite ν] [SFinite ρ] (f : S → U → ℂ)
    (hf : Measurable (Function.uncurry f))
    (hfin : ∫⁻ s : S, (∫⁻ u : U, ‖f s u‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) ∂ν < ∞) :
    MemLp (fun u : U => ∫ s : S, f s u ∂ν) 2 ρ := by
  have hsm : AEStronglyMeasurable (fun u : U => ∫ s : S, f s u ∂ν) ρ :=
    (hf.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  have hF : Measurable (Function.uncurry fun (s : S) (u : U) => ‖f s u‖ₑ) := hf.eNorm
  have hmink := lintegral_sq_lintegral_le ν ρ (fun (s : S) (u : U) => ‖f s u‖ₑ) hF
  have hle : ∫⁻ u : U, ‖∫ s : S, f s u ∂ν‖ₑ ^ (2 : ℕ) ∂ρ ≤
      ∫⁻ u : U, (∫⁻ s : S, ‖f s u‖ₑ ∂ν) ^ (2 : ℕ) ∂ρ := by
    refine lintegral_mono fun u : U => ?_
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hlt : ∫⁻ u : U, ‖∫ s : S, f s u ∂ν‖ₑ ^ (2 : ℕ) ∂ρ < ∞ :=
    lt_of_le_of_lt (hle.trans hmink) (ENNReal.pow_lt_top hfin)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne

/-- Fubini against a square-integrable function: if `∫ ‖f(s, ·)‖₂ ds < ∞` and `g ∈ L²`, then
`∫ (∫ f(s,u) ds) g(u) du = ∫ (∫ f(s,u) g(u) du) ds`. -/
theorem integral_integral_mul_swap {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (ν : Measure S) (ρ : Measure U) [SFinite ν] [SFinite ρ] (f : S → U → ℂ)
    (hf : Measurable (Function.uncurry f)) (g : U → ℂ) (hg : MemLp g 2 ρ)
    (hfin : ∫⁻ s : S, (∫⁻ u : U, ‖f s u‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) ∂ν < ∞) :
    ∫ u : U, (∫ s : S, f s u ∂ν) * g u ∂ρ = ∫ s : S, ∫ u : U, f s u * g u ∂ρ ∂ν := by
  have hfu : ∀ s : S, Measurable (fun u : U => f s u) := fun s : S =>
    hf.comp (measurable_const.prodMk measurable_id)
  have hgn : eLpNorm g 2 ρ = (∫⁻ u : U, ‖g u‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hhold : ∀ s : S, ∫⁻ u : U, ‖f s u‖ₑ * ‖g u‖ₑ ∂ρ ≤
      (∫⁻ u : U, ‖f s u‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) * eLpNorm g 2 ρ := by
    intro (s : S)
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
      (hfu s).eNorm.aemeasurable hg.aestronglyMeasurable.eNorm
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h
    rw [hgn]
    exact h
  have hint : Integrable (fun p : S × U => f p.1 p.2 * g p.2) (ν.prod ρ) := by
    have hm : AEStronglyMeasurable (fun p : S × U => f p.1 p.2 * g p.2) (ν.prod ρ) :=
      hf.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
    refine ⟨hm, ?_⟩
    show ∫⁻ p : S × U, ‖f p.1 p.2 * g p.2‖ₑ ∂(ν.prod ρ) < ∞
    calc ∫⁻ p : S × U, ‖f p.1 p.2 * g p.2‖ₑ ∂(ν.prod ρ)
        ≤ ∫⁻ s : S, ∫⁻ u : U, ‖f s u * g u‖ₑ ∂ρ ∂ν := lintegral_prod_le _
      _ = ∫⁻ s : S, ∫⁻ u : U, ‖f s u‖ₑ * ‖g u‖ₑ ∂ρ ∂ν := by simp only [eNorm_mul]
      _ ≤ ∫⁻ s : S, (∫⁻ u : U, ‖f s u‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) * eLpNorm g 2 ρ ∂ν :=
          lintegral_mono hhold
      _ = (∫⁻ s : S, (∫⁻ u : U, ‖f s u‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) ∂ν) * eLpNorm g 2 ρ :=
          lintegral_mul_const' _ _ hg.eLpNorm_ne_top
      _ < ∞ := ENNReal.mul_lt_top hfin hg.eLpNorm_lt_top
  have hint' : Integrable (Function.uncurry fun (u : U) (s : S) => f s u * g u) (ρ.prod ν) :=
    hint.swap
  calc ∫ u : U, (∫ s : S, f s u ∂ν) * g u ∂ρ = ∫ u : U, ∫ s : S, f s u * g u ∂ν ∂ρ := by
        congr 1
        funext (u : U)
        exact (integral_mul_const (g u) _).symm
    _ = ∫ s : S, ∫ u : U, f s u * g u ∂ρ ∂ν := integral_integral_swap hint'

section Isometry

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- `cW W a κ ∈ L²(Ω)` for `κ ∈ L²(0,∞)`. -/
theorem memLp_cW (hW : IsWhiteNoise μ K W) (a : Fin K) (κ : ℝ → ℂ)
    (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) : MemLp (cW W a κ) 2 μ := by
  have h1 : MemLp (fun x : Ω => (W a (fun u : ℝ => (κ u).re) x : ℂ)) 2 μ :=
    (WhiteNoise.memLp_W hW a _ hκ.re).ofReal
  have h2 : MemLp (fun x : Ω => (W a (fun u : ℝ => (κ u).im) x : ℂ)) 2 μ :=
    (WhiteNoise.memLp_W hW a _ hκ.im).ofReal
  exact h1.add (h2.const_mul I)

/-- `E[cW_a(κ) conj cW_b(κ')] = δ_{ab} ∫ κ conj κ'`. -/
theorem integral_cW_mul_conj (hW : IsWhiteNoise μ K W) (a b : Fin K) (κ κ' : ℝ → ℂ)
    (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hκ' : MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ x : Ω, cW W a κ x * (starRingEnd ℂ) (cW W b κ' x) ∂μ =
      if a = b then ∫ u in Ioi (0 : ℝ), κ u * (starRingEnd ℂ) (κ' u) else 0 := by
  have hκr : MemLp (fun u : ℝ => (κ u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.re
  have hκi : MemLp (fun u : ℝ => (κ u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.im
  have hκ'r : MemLp (fun u : ℝ => (κ' u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ'.re
  have hκ'i : MemLp (fun u : ℝ => (κ' u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ'.im
  set A : Ω → ℝ := W a (fun u : ℝ => (κ u).re) with hA_def
  set B : Ω → ℝ := W a (fun u : ℝ => (κ u).im) with hB_def
  set A' : Ω → ℝ := W b (fun u : ℝ => (κ' u).re) with hA'_def
  set B' : Ω → ℝ := W b (fun u : ℝ => (κ' u).im) with hB'_def
  have hA : MemLp A 2 μ := WhiteNoise.memLp_W hW a _ hκr
  have hB : MemLp B 2 μ := WhiteNoise.memLp_W hW a _ hκi
  have hA' : MemLp A' 2 μ := WhiteNoise.memLp_W hW b _ hκ'r
  have hB' : MemLp B' 2 μ := WhiteNoise.memLp_W hW b _ hκ'i
  have hpt : ∀ x : Ω, cW W a κ x * (starRingEnd ℂ) (cW W b κ' x) =
      ((A x * A' x + B x * B' x : ℝ) : ℂ) + I * ((B x * A' x - A x * B' x : ℝ) : ℂ) := by
    intro (x : Ω)
    simp only [cW]
    apply Complex.ext <;> simp <;> ring
  have i1 : Integrable (fun x : Ω => A x * A' x) μ := hA.integrable_mul hA'
  have i2 : Integrable (fun x : Ω => B x * B' x) μ := hB.integrable_mul hB'
  have i3 : Integrable (fun x : Ω => B x * A' x) μ := hB.integrable_mul hA'
  have i4 : Integrable (fun x : Ω => A x * B' x) μ := hA.integrable_mul hB'
  have i5 : Integrable (fun x : Ω => ((A x * A' x + B x * B' x : ℝ) : ℂ)) μ :=
    (i1.add i2).ofReal
  have i6 : Integrable (fun x : Ω => I * ((B x * A' x - A x * B' x : ℝ) : ℂ)) μ :=
    ((i3.sub i4).ofReal).const_mul I
  simp_rw [hpt]
  rw [integral_add i5 i6, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_add i1 i2, integral_sub i3 i4]
  rw [hA_def, hB_def, hA'_def, hB'_def,
    WhiteNoise.integral_W_mul hW a b _ _ hκr hκ'r,
    WhiteNoise.integral_W_mul hW a b _ _ hκi hκ'i,
    WhiteNoise.integral_W_mul hW a b _ _ hκi hκ'r,
    WhiteNoise.integral_W_mul hW a b _ _ hκr hκ'i]
  split_ifs with hab
  · have hptκ : ∀ u : ℝ, κ u * (starRingEnd ℂ) (κ' u) =
        (((κ u).re * (κ' u).re + (κ u).im * (κ' u).im : ℝ) : ℂ) +
          I * (((κ u).im * (κ' u).re - (κ u).re * (κ' u).im : ℝ) : ℂ) := by
      intro (u : ℝ)
      apply Complex.ext
      · simp
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
        ring
    have j1 : Integrable (fun u : ℝ => (κ u).re * (κ' u).re) (volume.restrict (Ioi (0 : ℝ))) :=
      hκr.integrable_mul hκ'r
    have j2 : Integrable (fun u : ℝ => (κ u).im * (κ' u).im) (volume.restrict (Ioi (0 : ℝ))) :=
      hκi.integrable_mul hκ'i
    have j3 : Integrable (fun u : ℝ => (κ u).im * (κ' u).re) (volume.restrict (Ioi (0 : ℝ))) :=
      hκi.integrable_mul hκ'r
    have j4 : Integrable (fun u : ℝ => (κ u).re * (κ' u).im) (volume.restrict (Ioi (0 : ℝ))) :=
      hκr.integrable_mul hκ'i
    have j5 : Integrable (fun u : ℝ =>
        (((κ u).re * (κ' u).re + (κ u).im * (κ' u).im : ℝ) : ℂ)) (volume.restrict (Ioi (0 : ℝ))) :=
      (j1.add j2).ofReal
    have j6 : Integrable (fun u : ℝ =>
        I * (((κ u).im * (κ' u).re - (κ u).re * (κ' u).im : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((j3.sub j4).ofReal).const_mul I
    simp_rw [hptκ]
    rw [integral_add j5 j6, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_add j1 j2, integral_sub j3 j4]
  · simp


variable {m : ℕ} {W₂ : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}

/-- `noiseGval isReal W j κ ∈ L²(Ω)` for `κ ∈ L²(0,∞)`. -/
theorem memLp_noiseGval (hW : IsWhiteNoise μ (2 * m) W₂) (isReal : Fin m → Prop) (j : Fin m)
    (κ : ℝ → ℂ) (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (noiseGval isReal W₂ j κ) 2 μ := by
  unfold noiseGval
  split_ifs with hj
  · exact memLp_cW hW _ κ hκ
  · have h1 : MemLp (fun x : Ω => cW W₂ ⟨2 * j, by omega⟩ κ x +
        I * cW W₂ ⟨2 * j + 1, by omega⟩ κ x) 2 μ :=
      (memLp_cW hW ⟨2 * j, by omega⟩ κ hκ).add
        ((memLp_cW hW ⟨2 * j + 1, by omega⟩ κ hκ).const_mul I)
    have h2 := h1.mul_const ((Real.sqrt 2 : ℂ)⁻¹)
    simpa only [div_eq_mul_inv] using h2

/-- `noiseGval` is an isometry: `E[𝒢(κ) conj 𝒢(κ')] = ∫ κ conj κ'`. -/
theorem integral_noiseGval_mul_conj (hW : IsWhiteNoise μ (2 * m) W₂) (isReal : Fin m → Prop)
    (j : Fin m) (κ κ' : ℝ → ℂ) (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hκ' : MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ x : Ω, noiseGval isReal W₂ j κ x * (starRingEnd ℂ) (noiseGval isReal W₂ j κ' x) ∂μ =
      ∫ u in Ioi (0 : ℝ), κ u * (starRingEnd ℂ) (κ' u) := by
  unfold noiseGval
  split_ifs with hj
  · rw [integral_cW_mul_conj hW _ _ κ κ' hκ hκ', ite_eq_left rfl]
  · set a : Fin (2 * m) := ⟨2 * j, by omega⟩ with ha_def
    set b : Fin (2 * m) := ⟨2 * j + 1, by omega⟩ with hb_def
    have hab : a ≠ b := by
      intro (h : a = b)
      have := congrArg Fin.val h
      simp only [ha_def, hb_def] at this
      omega
    have hba : b ≠ a := fun (h : b = a) => hab h.symm
    have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact_mod_cast this.ne'
    have hpt : ∀ x : Ω, (cW W₂ a κ x + I * cW W₂ b κ x) / (Real.sqrt 2 : ℂ) *
        (starRingEnd ℂ) ((cW W₂ a κ' x + I * cW W₂ b κ' x) / (Real.sqrt 2 : ℂ)) =
        (1 / 2 : ℂ) * (cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ a κ' x)) +
        (1 / 2 : ℂ) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ b κ' x)) +
        (I / 2) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ a κ' x)) -
        (I / 2) * (cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ b κ' x)) := by
      intro (x : Ω)
      have hs2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq, hs2]
      simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp
      ring_nf
      rw [Complex.I_sq, hs2sq]
      ring
    have hPa := memLp_cW hW a κ hκ
    have hPb := memLp_cW hW b κ hκ
    have hQa := (memLp_cW hW a κ' hκ').star
    have hQb := (memLp_cW hW b κ' hκ').star
    have i1 : Integrable (fun x : Ω => cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ a κ' x)) μ :=
      hPa.integrable_mul hQa
    have i2 : Integrable (fun x : Ω => cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ b κ' x)) μ :=
      hPb.integrable_mul hQb
    have i3 : Integrable (fun x : Ω => cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ a κ' x)) μ :=
      hPb.integrable_mul hQa
    have i4 : Integrable (fun x : Ω => cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ b κ' x)) μ :=
      hPa.integrable_mul hQb
    have j1 : Integrable (fun x : Ω =>
        (1 / 2 : ℂ) * (cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ a κ' x))) μ := i1.const_mul _
    have j2 : Integrable (fun x : Ω =>
        (1 / 2 : ℂ) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ b κ' x))) μ := i2.const_mul _
    have j3 : Integrable (fun x : Ω =>
        (I / 2) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ a κ' x))) μ := i3.const_mul _
    have j4 : Integrable (fun x : Ω =>
        (I / 2) * (cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ b κ' x))) μ := i4.const_mul _
    have j12 : Integrable (fun x : Ω =>
        (1 / 2 : ℂ) * (cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ a κ' x)) +
        (1 / 2 : ℂ) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ b κ' x))) μ := j1.add j2
    have j123 : Integrable (fun x : Ω =>
        (1 / 2 : ℂ) * (cW W₂ a κ x * (starRingEnd ℂ) (cW W₂ a κ' x)) +
        (1 / 2 : ℂ) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ b κ' x)) +
        (I / 2) * (cW W₂ b κ x * (starRingEnd ℂ) (cW W₂ a κ' x))) μ := j12.add j3
    simp_rw [hpt]
    rw [integral_sub j123 j4, integral_add j12 j3, integral_add j1 j2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cW_mul_conj hW a a κ κ' hκ hκ', integral_cW_mul_conj hW b b κ κ' hκ hκ',
      integral_cW_mul_conj hW b a κ κ' hκ hκ', integral_cW_mul_conj hW a b κ κ' hκ hκ',
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hba, ite_eq_right hab]
    ring


/-- `∫ f conj f = ∫ ‖f‖²` (as a complex number). -/
theorem integral_mul_conj_self {α : Type*} [MeasurableSpace α] {ρ : Measure α} (f : α → ℂ) :
    ∫ x : α, f x * (starRingEnd ℂ) (f x) ∂ρ = ((∫ x : α, ‖f x‖ ^ (2 : ℕ) ∂ρ : ℝ) : ℂ) := by
  simp_rw [Complex.mul_conj']
  rw [← integral_complex_ofReal]
  congr 1
  funext (x : α)
  push_cast
  rfl

/-- `∫⁻ ‖f‖ₑ² = ofReal (∫ ‖f‖²)` for `f ∈ L²`. -/
theorem lintegral_eNorm_sq_eq_ofReal {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 ρ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ (2 : ℕ) ∂ρ = ENNReal.ofReal (∫ x : α, ‖f x‖ ^ (2 : ℕ) ∂ρ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (ae_of_all _ fun x : α => by positivity)]
  congr 1
  funext (x : α)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The isometry in lintegral form: `E|𝒢(κ)|² = ∫_0^∞ |κ|²`. -/
theorem lintegral_noiseGval_sq (hW : IsWhiteNoise μ (2 * m) W₂) (isReal : Fin m → Prop)
    (j : Fin m) (κ : ℝ → ℂ) (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ x : Ω, ‖noiseGval isReal W₂ j κ x‖ₑ ^ (2 : ℕ) ∂μ =
      ∫⁻ u in Ioi (0 : ℝ), ‖κ u‖ₑ ^ (2 : ℕ) := by
  rw [lintegral_eNorm_sq_eq_ofReal (memLp_noiseGval hW isReal j κ hκ),
    lintegral_eNorm_sq_eq_ofReal hκ]
  congr 1
  have h := integral_noiseGval_mul_conj hW isReal j κ κ hκ hκ
  rw [integral_mul_conj_self, integral_mul_conj_self] at h
  exact_mod_cast h

end Isometry

/-- `(∫ ‖a h‖²)^{1/2} = ‖a‖ (∫ ‖h‖²)^{1/2}`. -/
theorem rpow_lintegral_const_mul_sq {α : Type*} [MeasurableSpace α] (ρ : Measure α) (a : ℂ)
    (h : α → ℂ) :
    (∫⁻ x : α, ‖a * h x‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) =
      ‖a‖ₑ * (∫⁻ x : α, ‖h x‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) := by
  simp_rw [eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end StochFubini

open StochFubini in
/-- **`StochFubiniDet`.** With `Φ = noiseGval isReal W j`, `K = ∫ c(s) k_s ds` and
`Y = ∫ c(s) X_s ds`: `K ∈ L²(0,∞)` and `Y ∈ L²(Ω)` by Minkowski; `E[Y conj Φ(κ')] = ⟨K, κ'⟩ =
E[Φ(K) conj Φ(κ')]` for every `κ' ∈ L²` by two Fubini steps and the isometry; so `D = Y - Φ(K)` is
orthogonal to every `Φ(κ')`, hence to `Y`, and `E|D|² = 0`. -/
theorem stochFubiniDet : StochFubiniDet := by
  intro Ω _ μ m W hW isReal j k c X hk hc hkL2 hfin hX hXv
  have : IsProbabilityMeasure μ := WhiteNoise.isProbabilityMeasure_of_isWhiteNoise hW
  have hf₁ : Measurable (Function.uncurry fun (s u : ℝ) => c s * k s u) :=
    (hc.comp measurable_fst).mul hk
  have hf₂ : Measurable (Function.uncurry fun (s : ℝ) (x : Ω) => c s * X s x) :=
    (hc.comp measurable_fst).mul (hX.comp measurable_swap)
  have hf₃ : Measurable
      (Function.uncurry fun (s : ℝ) (x : Ω) => (starRingEnd ℂ) (c s * X s x)) :=
    Complex.continuous_conj.measurable.comp hf₂
  have hXn : ∀ s : ℝ, ∫⁻ x : Ω, ‖X s x‖ₑ ^ (2 : ℕ) ∂μ =
      ∫⁻ u in Ioi (0 : ℝ), ‖k s u‖ₑ ^ (2 : ℕ) := by
    intro (s : ℝ)
    rw [lintegral_congr_ae ((hXv s).mono
      fun (x : Ω) (hx : X s x = noiseGval isReal W j (k s) x) => by rw [hx])]
    exact lintegral_noiseGval_sq hW isReal j (k s) (hkL2 s)
  have hfin₁ : ∫⁻ s : ℝ, (∫⁻ u : ℝ, ‖c s * k s u‖ₑ ^ (2 : ℕ) ∂(volume.restrict (Ioi (0 : ℝ))))
      ^ (1 / 2 : ℝ) < ∞ := by
    simp_rw [rpow_lintegral_const_mul_sq]
    exact hfin
  have hfin₂ : ∫⁻ s : ℝ, (∫⁻ x : Ω, ‖c s * X s x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) < ∞ := by
    simp_rw [rpow_lintegral_const_mul_sq, hXn]
    exact hfin
  have hfin₃ : ∫⁻ s : ℝ, (∫⁻ x : Ω, ‖(starRingEnd ℂ) (c s * X s x)‖ₑ ^ (2 : ℕ) ∂μ)
      ^ (1 / 2 : ℝ) < ∞ := by
    simp_rw [RCLike.eNorm_conj]
    exact hfin₂
  have hK : MemLp (fun u : ℝ => ∫ s : ℝ, c s * k s u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_two_integral volume _ (fun (s u : ℝ) => c s * k s u) hf₁ hfin₁
  have hY : MemLp (fun x : Ω => ∫ s : ℝ, c s * X s x) 2 μ :=
    memLp_two_integral volume μ (fun (s : ℝ) (x : Ω) => c s * X s x) hf₂ hfin₂
  refine ⟨hK, ?_⟩
  set K : ℝ → ℂ := fun u : ℝ => ∫ s : ℝ, c s * k s u with hK_def
  set Y : Ω → ℂ := fun x : Ω => ∫ s : ℝ, c s * X s x with hY_def
  -- the pairing of `Y` with values of the noise
  have key : ∀ κ' : ℝ → ℂ, MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ))) →
      ∫ x : Ω, Y x * (starRingEnd ℂ) (noiseGval isReal W j κ' x) ∂μ =
        ∫ u in Ioi (0 : ℝ), K u * (starRingEnd ℂ) (κ' u) := by
    intro (κ' : ℝ → ℂ) (hκ' : MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ))))
    have hΦ : MemLp (fun x : Ω => (starRingEnd ℂ) (noiseGval isReal W j κ' x)) 2 μ :=
      (memLp_noiseGval hW isReal j κ' hκ').star
    have hκ's : MemLp (fun u : ℝ => (starRingEnd ℂ) (κ' u)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      hκ'.star
    rw [integral_integral_mul_swap volume μ (fun (s : ℝ) (x : Ω) => c s * X s x) hf₂ _ hΦ hfin₂,
      integral_integral_mul_swap volume _ (fun (s u : ℝ) => c s * k s u) hf₁ _ hκ's hfin₁]
    refine integral_congr_ae (Eventually.of_forall fun s : ℝ => ?_)
    simp only [mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    rw [integral_congr_ae ((hXv s).mono
      fun (x : Ω) (hx : X s x = noiseGval isReal W j (k s) x) => by rw [hx])]
    exact integral_noiseGval_mul_conj hW isReal j (k s) κ' (hkL2 s) hκ'
  have hZ : MemLp (noiseGval isReal W j K) 2 μ := memLp_noiseGval hW isReal j K hK
  have hD : MemLp (fun x : Ω => Y x - noiseGval isReal W j K x) 2 μ := hY.sub hZ
  have hDorth : ∀ κ' : ℝ → ℂ, MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ))) →
      ∫ x : Ω, (Y x - noiseGval isReal W j K x) *
        (starRingEnd ℂ) (noiseGval isReal W j κ' x) ∂μ = 0 := by
    intro (κ' : ℝ → ℂ) (hκ' : MemLp κ' 2 (volume.restrict (Ioi (0 : ℝ))))
    have hc' : MemLp (fun x : Ω => (starRingEnd ℂ) (noiseGval isReal W j κ' x)) 2 μ :=
      (memLp_noiseGval hW isReal j κ' hκ').star
    have h1 : Integrable (fun x : Ω => Y x * (starRingEnd ℂ) (noiseGval isReal W j κ' x)) μ :=
      hY.integrable_mul hc'
    have h2 : Integrable (fun x : Ω => noiseGval isReal W j K x *
        (starRingEnd ℂ) (noiseGval isReal W j κ' x)) μ :=
      hZ.integrable_mul hc'
    simp_rw [sub_mul]
    rw [integral_sub h1 h2, key κ' hκ', integral_noiseGval_mul_conj hW isReal j K κ' hK hκ',
      sub_self]
  have hDY : ∫ x : Ω, (starRingEnd ℂ) (Y x) * (Y x - noiseGval isReal W j K x) ∂μ = 0 := by
    have hconj : ∀ x : Ω, (starRingEnd ℂ) (Y x) = ∫ s : ℝ, (starRingEnd ℂ) (c s * X s x) :=
      fun x : Ω => integral_conj.symm
    simp_rw [hconj]
    rw [integral_integral_mul_swap volume μ (fun (s : ℝ) (x : Ω) => (starRingEnd ℂ) (c s * X s x))
      hf₃ (fun x : Ω => Y x - noiseGval isReal W j K x) hD hfin₃]
    refine (integral_congr_ae (Eventually.of_forall fun s : ℝ => ?_)).trans (integral_zero ℝ ℂ)
    show ∫ x : Ω, (starRingEnd ℂ) (c s * X s x) * (Y x - noiseGval isReal W j K x) ∂μ = 0
    simp only [map_mul, mul_assoc]
    rw [integral_const_mul]
    rw [integral_congr_ae ((hXv s).mono
      fun (x : Ω) (hx : X s x = noiseGval isReal W j (k s) x) => by
        rw [hx, mul_comm ((starRingEnd ℂ) _)])]
    rw [hDorth (k s) (hkL2 s), mul_zero]
  have hDZ := hDorth K hK
  have hDD : ∫ x : Ω, (Y x - noiseGval isReal W j K x) *
      (starRingEnd ℂ) (Y x - noiseGval isReal W j K x) ∂μ = 0 := by
    have hcY : MemLp (fun x : Ω => (starRingEnd ℂ) (Y x)) 2 μ := hY.star
    have hcZ : MemLp (fun x : Ω => (starRingEnd ℂ) (noiseGval isReal W j K x)) 2 μ := hZ.star
    have h1 : Integrable (fun x : Ω => (Y x - noiseGval isReal W j K x) *
        (starRingEnd ℂ) (Y x)) μ := hD.integrable_mul hcY
    have h2 : Integrable (fun x : Ω => (Y x - noiseGval isReal W j K x) *
        (starRingEnd ℂ) (noiseGval isReal W j K x)) μ := hD.integrable_mul hcZ
    simp_rw [map_sub, mul_sub]
    rw [integral_sub h1 h2, hDZ, sub_zero]
    simp_rw [mul_comm (Y _ - noiseGval isReal W j K _)]
    exact hDY
  have hnorm : ∫ x : Ω, ‖Y x - noiseGval isReal W j K x‖ ^ (2 : ℕ) ∂μ = 0 := by
    rw [integral_mul_conj_self] at hDD
    exact_mod_cast hDD
  have hint : Integrable (fun x : Ω => ‖Y x - noiseGval isReal W j K x‖ ^ (2 : ℕ)) μ :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD
  have hae := (integral_eq_zero_iff_of_nonneg (fun x : Ω => by positivity) hint).1 hnorm
  filter_upwards [hae] with (x : Ω) hx
  have h0 : ‖Y x - noiseGval isReal W j K x‖ ^ (2 : ℕ) = 0 := hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

end

end LocalSigns
