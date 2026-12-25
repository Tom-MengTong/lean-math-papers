import LocalSigns.Interfaces3

/-!
# Analytic versions of white-noise integrals (round 3a, `AnalyticVersion.lean`)

Proof of the round-3a target `AnalyticVersion` of `Interfaces3.lean` for the paper:

* `analyticVersion (hgp : WhiteNoiseGaussianProcess) : AnalyticVersion`, the required form. Only
  the almost sure linearity of a white noise (the second component of `WhiteNoiseGaussianProcess`)
  is used: `analyticVersion_of_linNoise`.
* `analyticVersion_of_isWhiteNoise : AnalyticVersion`, unconditional: the linearity is also
  derived here from `IsWhiteNoise` alone (`AnalyticVersion.linNoise_of_isWhiteNoise`: the variance
  of `W(f + c g) - W f - c W g` is computed from the covariances `cov[W f, W g] = ∫ f g`, which
  come from the laws of `W f + W g`, and it vanishes).

The conclusion must be measurable for `m ⊗ Borel(ℂ)`, where `m` is only known to make the values
`W a (Re k z)`, `W a (Im k z)` (`z ∈ U`) measurable. The manuscript's Taylor-coefficient version uses white-noise
integrals of the Taylor coefficients of the kernel, which need not be `m`-measurable, so it is
used here only as an intermediate, non-measurable object, and the final version is rebuilt from
countably many values `X q = cW W a (k q)`, `q ∈ U`:

1. `localVersion` (the manuscript's route, on one disc). Let `k(·, u)` be holomorphic on
   `closedBall c R` and dominated there by `g ∈ L²(0,∞)` for `u > 0`. The Taylor coefficients
   `coef k c R n u` of `k(·, u)` at `c` (Cauchy integrals over the circle of radius `R`) are
   measurable in `u` (`measurable_coef`: a parametric integral of a jointly measurable integrand,
   continuous in the angle), bounded by `R⁻ⁿ g u` (`norm_coef_le`), and the Taylor remainder on
   `ball c (R/2)` after `N` terms is at most `2 · 2⁻ᴺ g u` (`norm_sub_sum_coef_le`). With the
   first-moment bound `E|cW W a f| ≤ 2‖f‖₂` (`lintegral_enorm_cW_le`, from the Gaussian laws),
   `E ∑ₙ |cW W a (coef n)| (R/2)ⁿ < ∞`, so the power series `∑ₙ (z - c)ⁿ cW W a (coef n)`
   converges absolutely on `ball c (R/2)` almost surely and is holomorphic there
   (`differentiableOn_tsum_of_summable_norm`). By linearity, `E|cW W a (k z) - (partial sum)|`
   and the expected tail are `O(2⁻ᴺ)`, so the series equals `cW W a (k z)` almost surely.
2. `regularize`. Let `q n` be simple functions with values in `U` converging pointwise to the
   identity on `U` (`SimpleFunc.approxOn`), and set
   `G z x = limUnder atTop (fun n => X (q n z) x)` for `z ∈ U` (`0` off `U`). It only uses the
   values `X q` at the countably many points of the ranges of the `q n`, so it is jointly
   measurable for `m ⊗ Borel` (`SimpleFunc.measurable_bind`, `StronglyMeasurable.limUnder`).
   Cover `U` by countably many discs carrying local versions (`countable_cover_nhdsWithin`).
   Almost surely each local version is holomorphic on its disc and agrees with `X` at the
   countably many points `q n z` in the disc; for such `x`, continuity of the local version gives
   `G z x = (local version) z x` on each disc. Hence `G` is almost surely holomorphic on `U` and
   a version of `X`. No patching through the identity theorem is needed, and neither the
   measurability of the local versions nor `m ≤ mΩ` is used.

The domination hypothesis of `AnalyticVersion` is used only on a closed disc inside both `U` and
the given ball. Helper declarations are in the namespace `LocalSigns.AnalyticVersion`. Every bound
variable in a statement has an explicit type.
-/

namespace LocalSigns.AnalyticVersion

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

/-! ## Moments and linearity of white-noise values -/

section Noise

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- The law of a single white-noise value. -/
lemma hasLaw_single (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasLaw (W a h) (gaussianReal 0 (Real.toNNReal (∫ u in Ioi (0 : ℝ), h u * h u))) μ := by
  have := hW.gauss 1 (fun _ : Fin 1 => a) (fun _ : Fin 1 => h) (fun _ : Fin 1 => hh)
  simpa using this

lemma memLp_W (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) : MemLp (W a h) 2 μ :=
  (hasLaw_single hW a hh).memLp (memLp_id_gaussianReal 2)

lemma integral_W (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) : μ[W a h] = 0 := by
  rw [(hasLaw_single hW a hh).integral_eq, integral_id_gaussianReal]

lemma variance_W (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Var[W a h; μ] = ∫ u in Ioi (0 : ℝ), h u * h u := by
  rw [(hasLaw_single hW a hh).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (setIntegral_nonneg measurableSet_Ioi
      fun (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) => mul_self_nonneg (h u))]

lemma measurable_cW (hW : IsWhiteNoise μ K W) (a : Fin K) (f : ℝ → ℂ) :
    Measurable (cW W a f) := by
  unfold cW
  exact (Complex.measurable_ofReal.comp (hW.meas a _)).add
    (measurable_const.mul (Complex.measurable_ofReal.comp (hW.meas a _)))

/-- Left linearity of the pairing `∫_0^∞ f g`. -/
lemma setIntegral_Ioi_add_mul_mul {f g ψ : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) (hψ : MemLp ψ 2 (volume.restrict (Ioi (0 : ℝ))))
    (c : ℝ) :
    ∫ u in Ioi (0 : ℝ), (f u + c * g u) * ψ u =
      (∫ u in Ioi (0 : ℝ), f u * ψ u) + c * ∫ u in Ioi (0 : ℝ), g u * ψ u := by
  have h1 : Integrable (fun u : ℝ => f u * ψ u) (volume.restrict (Ioi (0 : ℝ))) :=
    hf.integrable_mul hψ
  have h2 : Integrable (fun u : ℝ => c * (g u * ψ u)) (volume.restrict (Ioi (0 : ℝ))) :=
    (hg.integrable_mul hψ).const_mul c
  rw [← integral_const_mul, ← integral_add h1 h2]
  congr 1
  funext u
  ring

lemma setIntegral_Ioi_mul_comm (f g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), f u * g u = ∫ u in Ioi (0 : ℝ), g u * f u := by
  congr 1
  funext u
  ring

section Probability

variable [IsProbabilityMeasure μ]

/-- Second moment of a white-noise value. -/
lemma lintegral_sq_W (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ (x : Ω), ‖W a h x‖ₑ ^ 2 ∂μ = ∫⁻ u in Ioi (0 : ℝ), ‖h u‖ₑ ^ 2 := by
  have h1 : ∫⁻ (x : Ω), ‖W a h x‖ₑ ^ 2 ∂μ = evariance (W a h) μ := by
    simp [evariance, integral_W hW a hh]
  have hnn : 0 ≤ ∫ u in Ioi (0 : ℝ), h u * h u :=
    setIntegral_nonneg measurableSet_Ioi fun (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) => mul_self_nonneg (h u)
  rw [h1, ← ofReal_variance (memLp_W hW a hh), variance_W hW a hh]
  have hint : Integrable (fun u : ℝ => h u * h u) (volume.restrict (Ioi (0 : ℝ))) := by
    simpa [sq] using hh.integrable_sq
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u : ℝ => mul_self_nonneg (h u))]
  refine lintegral_congr fun u : ℝ => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]

/-- The `L²` isometry, in `eLpNorm` form. -/
lemma eLpNorm_W (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) :
    eLpNorm (W a h) 2 μ = eLpNorm h 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hW.meas a h).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_sq_W hW a hh]

/-- First absolute moment of a white-noise value. -/
lemma lintegral_enorm_W_le (hW : IsWhiteNoise μ K W) (a : Fin K) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ (x : Ω), ‖W a h x‖ₑ ∂μ ≤ eLpNorm h 2 (volume.restrict (Ioi (0 : ℝ))) := by
  calc ∫⁻ (x : Ω), ‖W a h x‖ₑ ∂μ ≤ eLpNorm (W a h) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm (W a h) 2 μ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ = _ := eLpNorm_W hW a hh

/-- First absolute moment of a complex white-noise integral: `E|cW W a f| ≤ 2‖f‖₂`. -/
lemma lintegral_enorm_cW_le (hW : IsWhiteNoise μ K W) (a : Fin K) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ (x : Ω), ‖cW W a f x‖ₑ ∂μ ≤ 2 * eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hre : MemLp (fun u : ℝ => (f u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hf.re
  have him : MemLp (fun u : ℝ => (f u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hf.im
  have h1 : eLpNorm (fun u : ℝ => (f u).re) 2 (volume.restrict (Ioi (0 : ℝ))) ≤
      eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) :=
    eLpNorm_mono hre.aestronglyMeasurable fun u : ℝ => by
      simpa using Complex.abs_re_le_norm (f u)
  have h2 : eLpNorm (fun u : ℝ => (f u).im) 2 (volume.restrict (Ioi (0 : ℝ))) ≤
      eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) :=
    eLpNorm_mono him.aestronglyMeasurable fun u : ℝ => by
      simpa using Complex.abs_im_le_norm (f u)
  calc ∫⁻ (x : Ω), ‖cW W a f x‖ₑ ∂μ
      ≤ ∫⁻ (x : Ω), (‖W a (fun u : ℝ => (f u).re) x‖ₑ + ‖W a (fun u : ℝ => (f u).im) x‖ₑ) ∂μ := by
        refine lintegral_mono fun x : Ω => ?_
        unfold cW
        refine (eNorm_add_le _ _).trans (le_of_eq ?_)
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Complex.norm_real]
    _ = ∫⁻ (x : Ω), ‖W a (fun u : ℝ => (f u).re) x‖ₑ ∂μ + ∫⁻ (x : Ω), ‖W a (fun u : ℝ => (f u).im) x‖ₑ ∂μ :=
        lintegral_add_left (hW.meas a _).eNorm _
    _ ≤ eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) + eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) :=
        add_le_add ((lintegral_enorm_W_le hW a hre).trans h1)
          ((lintegral_enorm_W_le hW a him).trans h2)
    _ = 2 * eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) := by rw [two_mul]

/-- Covariance of two values of the same noise, from the law of their sum. -/
lemma covariance_W (hW : IsWhiteNoise μ K W) (a : Fin K) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    cov[W a f, W a g; μ] = ∫ u in Ioi (0 : ℝ), f u * g u := by
  have hsum := hW.gauss 2 (fun _ : Fin 2 => a) ![f, g] (fun i : Fin 2 => by fin_cases i <;> simpa)
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    ite_true] at hsum
  have hfg : MemLp (fun u : ℝ => f u + 1 * g u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hf.add (hg.const_mul 1)
  have hS : ((∫ u in Ioi (0 : ℝ), f u * f u) + ∫ u in Ioi (0 : ℝ), f u * g u) +
      ((∫ u in Ioi (0 : ℝ), g u * f u) + ∫ u in Ioi (0 : ℝ), g u * g u) =
      ∫ u in Ioi (0 : ℝ), (f u + 1 * g u) * (f u + 1 * g u) := by
    rw [setIntegral_Ioi_add_mul_mul hf hg hfg 1,
      setIntegral_Ioi_mul_comm f (fun u : ℝ => f u + 1 * g u),
      setIntegral_Ioi_mul_comm g (fun u : ℝ => f u + 1 * g u),
      setIntegral_Ioi_add_mul_mul hf hg hf 1, setIntegral_Ioi_add_mul_mul hf hg hg 1,
      setIntegral_Ioi_mul_comm g f]
    ring
  have hS0 : 0 ≤ ((∫ u in Ioi (0 : ℝ), f u * f u) + ∫ u in Ioi (0 : ℝ), f u * g u) +
      ((∫ u in Ioi (0 : ℝ), g u * f u) + ∫ u in Ioi (0 : ℝ), g u * g u) := by
    rw [hS]
    exact setIntegral_nonneg measurableSet_Ioi
      fun (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) => mul_self_nonneg _
  have hvar := hsum.variance_eq
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ hS0,
    variance_fun_add (memLp_W hW a hf) (memLp_W hW a hg), variance_W hW a hf,
    variance_W hW a hg, setIntegral_Ioi_mul_comm g f] at hvar
  linarith

end Probability

/-- Almost sure linearity of the noise `a` (the second component of `WhiteNoiseGaussianProcess`,
for one noise). -/
def LinNoise (μ : Measure Ω) (W : Fin K → (ℝ → ℝ) → Ω → ℝ) (a : Fin K) : Prop :=
  ∀ (f g : ℝ → ℝ) (c : ℝ), MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) →
    MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) →
    W a (fun u : ℝ => f u + c * g u) =ᵐ[μ] fun x : Ω => W a f x + c * W a g x

/-- Almost sure linearity of a white noise, from `IsWhiteNoise` alone: the variance of
`W (f + c g) - (W f + c W g)` is `‖(f + c g) - f - c g‖² = 0`, and its mean is `0`. -/
lemma linNoise_of_isWhiteNoise [IsProbabilityMeasure μ] (hW : IsWhiteNoise μ K W) (a : Fin K) :
    LinNoise μ W a := by
  intro f g c hf hg
  have hh : MemLp (fun u : ℝ => f u + c * g u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hf.add (hg.const_mul c)
  have hgc : MemLp (fun x : Ω => c * W a g x) 2 μ := (memLp_W hW a hg).const_mul c
  have hZ : MemLp (fun x : Ω => W a f x + c * W a g x) 2 μ := (memLp_W hW a hf).add hgc
  have hY : MemLp (fun x : Ω => W a (fun u : ℝ => f u + c * g u) x - (W a f x + c * W a g x))
      2 μ := (memLp_W hW a hh).sub hZ
  have e1 := setIntegral_Ioi_add_mul_mul hf hg hf c
  have e2 := setIntegral_Ioi_add_mul_mul hf hg hg c
  have e3 := setIntegral_Ioi_add_mul_mul hf hg hh c
  rw [setIntegral_Ioi_mul_comm f (fun u : ℝ => f u + c * g u),
    setIntegral_Ioi_mul_comm g (fun u : ℝ => f u + c * g u), e1, e2] at e3
  have hcov : cov[W a (fun u : ℝ => f u + c * g u), fun x : Ω => W a f x + c * W a g x; μ] =
      cov[W a (fun u : ℝ => f u + c * g u), W a f; μ] +
        c * cov[W a (fun u : ℝ => f u + c * g u), W a g; μ] := by
    rw [← covariance_const_mul_right]
    exact covariance_add_right (memLp_W hW a hh) (memLp_W hW a hf) hgc
  have hvar : Var[fun x : Ω => W a (fun u : ℝ => f u + c * g u) x - (W a f x + c * W a g x); μ]
      = 0 := by
    rw [variance_fun_sub (memLp_W hW a hh) hZ, variance_fun_add (memLp_W hW a hf) hgc, hcov,
      covariance_const_mul_right, variance_const_mul, variance_W hW a hh, variance_W hW a hf,
      variance_W hW a hg, covariance_W hW a hh hf, covariance_W hW a hh hg,
      covariance_W hW a hf hg, e1, e2, e3, setIntegral_Ioi_mul_comm g f]
    ring
  have hmean :
      μ[fun x : Ω => W a (fun u : ℝ => f u + c * g u) x - (W a f x + c * W a g x)] = 0 := by
    rw [integral_sub ((memLp_W hW a hh).integrable one_le_two) (hZ.integrable one_le_two),
      integral_add ((memLp_W hW a hf).integrable one_le_two) (hgc.integrable one_le_two),
      integral_const_mul, integral_W hW a hh, integral_W hW a hf, integral_W hW a hg]
    ring
  filter_upwards [ae_eq_integral_of_variance_eq_zero hY hvar] with x hx
  rw [hmean, sub_eq_zero] at hx
  exact hx

/-- Complex linearity of `cW`. -/
lemma cW_add_mul {a : Fin K} (hlin : LinNoise μ W a) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    (l : ℂ) :
    cW W a (fun u : ℝ => f u + l * g u) =ᵐ[μ] fun x : Ω => cW W a f x + l * cW W a g x := by
  have hfr : MemLp (fun u : ℝ => (f u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hf.re
  have hfi : MemLp (fun u : ℝ => (f u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hf.im
  have hgr : MemLp (fun u : ℝ => (g u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hg.re
  have hgi : MemLp (fun u : ℝ => (g u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hg.im
  have h1 : MemLp (fun u : ℝ => (f u).re + l.re * (g u).re) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hfr.add (hgr.const_mul l.re)
  have h2 : MemLp (fun u : ℝ => (f u).im + l.re * (g u).im) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hfi.add (hgi.const_mul l.re)
  have ere : (fun u : ℝ => (f u + l * g u).re) =
      fun u : ℝ => ((f u).re + l.re * (g u).re) + (-l.im) * (g u).im := by
    funext u; simp only [Complex.add_re, Complex.mul_re]; ring
  have eim : (fun u : ℝ => (f u + l * g u).im) =
      fun u : ℝ => ((f u).im + l.re * (g u).im) + l.im * (g u).re := by
    funext u; simp only [Complex.add_im, Complex.mul_im]; ring
  have Are := hlin _ _ (-l.im) h1 hgi
  have Are' := hlin _ _ l.re hfr hgr
  have Aim := hlin _ _ l.im h2 hgr
  have Aim' := hlin _ _ l.re hfi hgi
  unfold cW
  rw [ere, eim]
  filter_upwards [Are, Are', Aim, Aim'] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  apply Complex.ext <;> simp <;> ring

lemma cW_zero {a : Fin K} (hlin : LinNoise μ W a) :
    cW W a (fun _ : ℝ => (0 : ℂ)) =ᵐ[μ] fun _ : Ω => (0 : ℂ) := by
  have h := cW_add_mul hlin (f := fun _ : ℝ => (0 : ℂ)) (g := fun _ : ℝ => (0 : ℂ))
    MemLp.zero' MemLp.zero' 1
  simp only [mul_zero, add_zero, one_mul] at h
  filter_upwards [h] with x hx
  have : cW W a (fun _ : ℝ => (0 : ℂ)) x + cW W a (fun _ : ℝ => (0 : ℂ)) x =
      cW W a (fun _ : ℝ => (0 : ℂ)) x + 0 := by rw [add_zero]; exact hx.symm
  exact add_left_cancel this

lemma cW_sub {a : Fin K} (hlin : LinNoise μ W a) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    cW W a (fun u : ℝ => f u - g u) =ᵐ[μ] fun x : Ω => cW W a f x - cW W a g x := by
  have h := cW_add_mul hlin hf hg (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

lemma cW_sum_range {a : Fin K} (hlin : LinNoise μ W a) (l : ℕ → ℂ) (F : ℕ → ℝ → ℂ)
    (hF : ∀ n : ℕ, MemLp (F n) 2 (volume.restrict (Ioi (0 : ℝ)))) (N : ℕ) :
    cW W a (fun u : ℝ => ∑ n ∈ Finset.range N, l n * F n u) =ᵐ[μ]
      fun x : Ω => ∑ n ∈ Finset.range N, l n * cW W a (F n) x := by
  induction N with
  | zero => simpa using cW_zero hlin
  | succ N ih =>
    have hS : MemLp (fun u : ℝ => ∑ n ∈ Finset.range N, l n * F n u) 2
        (volume.restrict (Ioi (0 : ℝ))) :=
      memLp_finsetSum _ fun (n : ℕ) (_ : n ∈ Finset.range N) => (hF n).const_mul (l n)
    have h := cW_add_mul hlin hS (hF N) (l N)
    simp only [Finset.sum_range_succ]
    filter_upwards [h, ih] with x hx hy
    rw [hx, hy]

end Noise

/-! ## Taylor coefficients of the kernel -/

section Kernel

/-- The kernel set to `0` for `u ≤ 0` (so that it is continuous in `w` on the circle for every
`u`, which makes the Taylor coefficients measurable in `u`). -/
def kpos (k : ℂ → ℝ → ℂ) (w : ℂ) (u : ℝ) : ℂ := if 0 < u then k w u else 0

/-- The `n`-th Taylor coefficient at `c` of `w ↦ k w u` (for `u > 0`), as the Cauchy integral
over the circle of radius `R`; it vanishes for `u ≤ 0`. -/
def coef (k : ℂ → ℝ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ w in C(c, R), ((w - c)⁻¹ ^ n * (w - c)⁻¹) * kpos k w u

lemma measurable_coef {k : ℂ → ℝ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hk_meas : ∀ w ∈ sphere c R, Measurable (k w))
    (hk_cont : ∀ u : ℝ, 0 < u → ContinuousOn (fun w : ℂ => k w u) (sphere c R)) (n : ℕ) :
    Measurable (coef k c R n) := by
  let F : ℝ → ℝ → ℂ := fun (θ : ℝ) (u : ℝ) => deriv (circleMap c R) θ •
    (((circleMap c R θ - c)⁻¹ ^ n * (circleMap c R θ - c)⁻¹) * kpos k (circleMap c R θ) u)
  have hF : Measurable (Function.uncurry F) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro u
      by_cases hu : 0 < u
      · simp only [F, kpos, ite_eq_left hu, deriv_circleMap]
        have h1 : Continuous fun θ : ℝ => k (circleMap c R θ) u :=
          (hk_cont u hu).comp_continuous (continuous_circleMap c R)
            (fun θ : ℝ => circleMap_mem_sphere c hR.le θ)
        have h2 : Continuous fun θ : ℝ => (circleMap c R θ - c)⁻¹ :=
          ((continuous_circleMap c R).sub continuous_const).inv₀
            (fun θ : ℝ => sub_ne_zero.2 (circleMap_ne_center hR.ne'))
        exact ((continuous_circleMap 0 R).mul continuous_const).smul (((h2.pow n).mul h2).mul h1)
      · simp only [F, kpos, ite_eq_right hu, mul_zero, smul_zero]
        exact continuous_const
    · intro θ
      have hw : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR.le θ
      have : Measurable (kpos k (circleMap c R θ)) :=
        Measurable.ite measurableSet_Ioi (hk_meas _ hw) measurable_const
      simp only [F, smul_eq_mul]
      exact measurable_const.mul (measurable_const.mul this)
  have h2 := (hF.stronglyMeasurable.integral_prod_left
    (μ := volume.restrict (Ioc 0 (2 * π)))).measurable
  have : coef k c R n = fun u : ℝ => (2 * π * I)⁻¹ * ∫ θ in Ioc 0 (2 * π), F θ u := by
    funext u
    simp only [coef, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, F]
  rw [this]
  exact measurable_const.mul h2

/-- Cauchy estimate for the coefficients. -/
lemma norm_coef_le {k : ℂ → ℝ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {u : ℝ} {M : ℝ}
    (hM : ∀ w ∈ sphere c R, ‖k w u‖ ≤ M) (hu : 0 < u) (n : ℕ) :
    ‖coef k c R n u‖ ≤ R⁻¹ ^ n * M := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun w : ℂ => ((w - c)⁻¹ ^ n * (w - c)⁻¹) * kpos k w u) (c := c) (R := R)
    (C := R⁻¹ ^ n * R⁻¹ * M) hR.le (by
      intro w hw
      have hwc : ‖w - c‖ = R := by rwa [mem_sphere_iff_norm] at hw
      simp only [kpos, ite_eq_left hu, norm_mul, norm_pow, norm_inv, hwc]
      gcongr
      exact hM w hw)
  rw [coef, ← smul_eq_mul]
  refine h.trans (le_of_eq ?_)
  field_simp

/-- The Taylor expansion of `k(·, u)` at `c`. -/
lemma hasSum_coef {k : ℂ → ℝ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {u : ℝ} (hu : 0 < u)
    (hd : DifferentiableOn ℂ (fun w : ℂ => k w u) (closedBall c R)) {z : ℂ} (hz : z ∈ ball c R) :
    HasSum (fun n : ℕ => (z - c) ^ n * coef k c R n u) (k z u) := by
  lift R to ℝ≥0 using hR.le
  have hps := hd.hasFPowerSeriesOnBall (by exact_mod_cast hR)
  have hz' : z - c ∈ Metric.eball (0 : ℂ) R := by
    rw [mem_eball_zero_iff, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    rw [mem_ball, dist_eq_norm] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hR)).2 hz
  have := hps.hasSum hz'
  simp only [add_sub_cancel] at this
  convert this using 1
  funext n
  rw [cauchyPowerSeries_apply, coef, smul_eq_mul, ← mul_assoc, mul_comm ((z - c) ^ n), mul_assoc,
    ← circleIntegral.integral_const_mul]
  congr 2
  funext w
  simp only [kpos, ite_eq_left hu, smul_eq_mul, div_eq_mul_inv, mul_pow]
  ring

/-- The Taylor remainder on the half disc. -/
lemma norm_sub_sum_coef_le {k : ℂ → ℝ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {u : ℝ} (hu : 0 < u)
    (hd : DifferentiableOn ℂ (fun w : ℂ => k w u) (closedBall c R)) {M : ℝ}
    (hM : ∀ w ∈ sphere c R, ‖k w u‖ ≤ M) {z : ℂ} (hz : z ∈ ball c (R / 2)) (N : ℕ) :
    ‖k z u - ∑ n ∈ Finset.range N, (z - c) ^ n * coef k c R n u‖ ≤ 2 * (1 / 2) ^ N * M := by
  have hzR : z ∈ ball c R := ball_subset_ball (by linarith) hz
  have hs := hasSum_coef hR hu hd hzR
  have hs' := (hasSum_nat_add_iff' N).mpr hs
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + N) * M) (2 * (1 / 2) ^ N * M) := by
    have := (hasSum_geometric_two).mul_left ((1 / 2 : ℝ) ^ N * M)
    convert this using 1
    · funext n; ring
    · ring
  refine hs'.norm_le_of_bounded hg fun n : ℕ => ?_
  have hzc : ‖z - c‖ ≤ R / 2 := by rw [mem_ball, dist_eq_norm] at hz; exact hz.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (circleMap_mem_sphere c hR.le 0))
  rw [norm_mul, norm_pow]
  calc ‖z - c‖ ^ (n + N) * ‖coef k c R (n + N) u‖
      ≤ (R / 2) ^ (n + N) * (R⁻¹ ^ (n + N) * M) := by
        gcongr
        exact norm_coef_le hR hM hu (n + N)
    _ = (1 / 2) ^ (n + N) * M := by
        rw [← mul_assoc, ← mul_pow]
        congr 2
        field_simp

lemma memLp_of_le_dom {f : ℝ → ℂ} (hf : Measurable f) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) (hfg : ∀ u : ℝ, 0 < u → ‖f u‖ ≤ g u) :
    MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) :=
  hg.of_le hf.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
    fun (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) =>
      (hfg u hu).trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le))

lemma eLpNorm_le_of_le_dom {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ)))) {g : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hfg : ∀ u : ℝ, 0 < u → ‖f u‖ ≤ C * g u) :
    eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) ≤
      ENNReal.ofReal C * eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ))) := by
  calc eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ)))
      ≤ eLpNorm (C • g) 2 (volume.restrict (Ioi (0 : ℝ))) :=
        eLpNorm_mono_ae hf (ae_restrict_of_forall_mem measurableSet_Ioi
          fun (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) => by
            simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
            exact (hfg u hu).trans (le_abs_self _))
    _ = ENNReal.ofReal C * eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ))) := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC]

lemma ofReal_two_mul_half_pow (N : ℕ) :
    ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) = 2 * 2⁻¹ ^ N := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

end Kernel

/-! ## Local analytic versions -/

section Local

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
  {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- **Local analytic version.** If `k(·, u)` is holomorphic on `closedBall c R` and dominated
there by `g ∈ L²(0,∞)` for every `u > 0`, the white-noise integrals `cW W a (k z)` have a version
on `ball c (R / 2)` that is almost surely holomorphic there: the power series in `z - c` whose
coefficients are the white-noise integrals of the Taylor coefficients of the kernel. (This version
need not be measurable for a given sub-σ-algebra; see `regularize`.) -/
theorem localVersion (hW : IsWhiteNoise μ K W) (a : Fin K) (hlin : LinNoise μ W a)
    (k : ℂ → ℝ → ℂ) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hk_meas : ∀ w ∈ closedBall c R, Measurable (k w))
    (hk_hol : ∀ u : ℝ, 0 < u → DifferentiableOn ℂ (fun w : ℂ => k w u) (closedBall c R))
    (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    (hk_dom : ∀ w ∈ closedBall c R, ∀ u : ℝ, 0 < u → ‖k w u‖ ≤ g u) :
    ∃ G' : ℂ → Ω → ℂ, (∀ᵐ (x : Ω) ∂μ, DifferentiableOn ℂ (fun z : ℂ => G' z x) (ball c (R / 2))) ∧
      ∀ z ∈ ball c (R / 2), G' z =ᵐ[μ] cW W a (k z) := by
  have hsph : sphere c R ⊆ closedBall c R := sphere_subset_closedBall
  have hcm : ∀ n : ℕ, Measurable (coef k c R n) := fun n : ℕ =>
    measurable_coef hR (fun (w : ℂ) (hw : w ∈ sphere c R) => hk_meas w (hsph hw))
      (fun (u : ℝ) (hu : 0 < u) => (hk_hol u hu).continuousOn.mono hsph) n
  have hcle : ∀ (n : ℕ) (u : ℝ), 0 < u → ‖coef k c R n u‖ ≤ R⁻¹ ^ n * g u :=
    fun (n : ℕ) (u : ℝ) (hu : 0 < u) =>
      norm_coef_le hR (fun (w : ℂ) (hw : w ∈ sphere c R) => hk_dom w (hsph hw) u hu) hu n
  have hcL : ∀ n : ℕ, MemLp (coef k c R n) 2 (volume.restrict (Ioi (0 : ℝ))) := fun n : ℕ =>
    memLp_of_le_dom (hcm n) (hg.const_mul (R⁻¹ ^ n)) (hcle n)
  set E : ℝ≥0∞ := eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ))) with hE_def
  have hE : E ≠ ∞ := hg.eLpNorm_ne_top
  have hcE : ∀ n : ℕ, eLpNorm (coef k c R n) 2 (volume.restrict (Ioi (0 : ℝ))) ≤
      ENNReal.ofReal (R⁻¹ ^ n) * E := fun n : ℕ =>
    eLpNorm_le_of_le_dom (hcm n).aestronglyMeasurable (by positivity) (hcle n)
  -- the random Taylor coefficients
  set A : ℕ → Ω → ℂ := fun n : ℕ => cW W a (coef k c R n) with hA_def
  have hAm : ∀ n : ℕ, Measurable (A n) := fun n : ℕ => measurable_cW hW a _
  set ρ : ℝ := R / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hAρ : ∀ n : ℕ, ∫⁻ (x : Ω), ‖A n x‖ₑ * ENNReal.ofReal (ρ ^ n) ∂μ ≤ 2 * E * 2⁻¹ ^ n := by
    intro n
    rw [lintegral_mul_const _ (hAm n).eNorm]
    calc (∫⁻ (x : Ω), ‖A n x‖ₑ ∂μ) * ENNReal.ofReal (ρ ^ n)
        ≤ 2 * (ENNReal.ofReal (R⁻¹ ^ n) * E) * ENNReal.ofReal (ρ ^ n) := by
          gcongr
          exact (lintegral_enorm_cW_le hW a (hcL n)).trans (by gcongr; exact hcE n)
      _ = 2 * E * (ENNReal.ofReal (R⁻¹ ^ n) * ENNReal.ofReal (ρ ^ n)) := by ring
      _ = 2 * E * 2⁻¹ ^ n := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          have : R⁻¹ * ρ = 2⁻¹ := by rw [hρ_def]; field_simp
          rw [this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
  have hTm : ∀ N : ℕ,
      Measurable fun x : Ω => ∑' n : ℕ, ‖A (n + N) x‖ₑ * ENNReal.ofReal (ρ ^ (n + N)) :=
    fun N : ℕ => Measurable.tsum fun n : ℕ => (hAm (n + N)).eNorm.mul_const _
  have hT : ∀ N : ℕ, ∫⁻ (x : Ω), ∑' n : ℕ, ‖A (n + N) x‖ₑ * ENNReal.ofReal (ρ ^ (n + N)) ∂μ ≤
      4 * E * 2⁻¹ ^ N := by
    intro N
    rw [lintegral_tsum (fun n : ℕ => ((hAm (n + N)).eNorm.mul_const _).aemeasurable)]
    calc ∑' n : ℕ, ∫⁻ (x : Ω), ‖A (n + N) x‖ₑ * ENNReal.ofReal (ρ ^ (n + N)) ∂μ
        ≤ ∑' n : ℕ, 2 * E * 2⁻¹ ^ (n + N) := tsum_le_tsum fun n : ℕ => hAρ (n + N)
      _ = 4 * E * 2⁻¹ ^ N := by
          simp_rw [pow_add]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv]
          ring
  have hsum_ae : ∀ᵐ (x : Ω) ∂μ, ∑' n : ℕ, ‖A n x‖ₑ * ENNReal.ofReal (ρ ^ n) < ∞ := by
    have h0 := hT 0
    simp only [add_zero, pow_zero, mul_one] at h0
    exact ae_lt_top (by simpa using hTm 0)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hE) h0)
  have hsumm : ∀ x : Ω, ∑' n : ℕ, ‖A n x‖ₑ * ENNReal.ofReal (ρ ^ n) < ∞ →
      Summable (fun n : ℕ => ‖A n x‖ * ρ ^ n) := by
    intro x hx
    refine (ENNReal.summable_toReal hx.ne).congr fun n : ℕ => ?_
    rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨fun (z : ℂ) (x : Ω) => ∑' n : ℕ, (z - c) ^ n * A n x, ?_, ?_⟩
  · -- almost sure holomorphy
    filter_upwards [hsum_ae] with x hx
    refine differentiableOn_tsum_of_summable_norm (hsumm x hx) (fun n : ℕ => by fun_prop)
      isOpen_ball (fun (n : ℕ) (w : ℂ) (hw : w ∈ ball c ρ) => ?_)
    rw [norm_mul, norm_pow, mul_comm]
    have hw' : ‖w - c‖ ≤ ρ := by rw [mem_ball, dist_eq_norm] at hw; exact hw.le
    gcongr
  · -- version
    intro z hz
    have hzc : ‖z - c‖ < ρ := by rw [mem_ball, dist_eq_norm] at hz; exact hz
    have hzB : z ∈ closedBall c R := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
    have hkz : MemLp (k z) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      memLp_of_le_dom (hk_meas z hzB) hg (hk_dom z hzB)
    -- the partial sums are close to `cW W a (k z)` in `L¹`
    have hdiff : ∀ N : ℕ,
        ∫⁻ (x : Ω), ‖cW W a (k z) x - ∑ n ∈ Finset.range N, (z - c) ^ n * A n x‖ₑ ∂μ ≤
          4 * E * 2⁻¹ ^ N := by
      intro N
      have hS : MemLp (fun u : ℝ => ∑ n ∈ Finset.range N, (z - c) ^ n * coef k c R n u) 2
          (volume.restrict (Ioi (0 : ℝ))) :=
        memLp_finsetSum _ fun (n : ℕ) (_ : n ∈ Finset.range N) => (hcL n).const_mul _
      have h1 := cW_sub hlin hkz hS
      have h2 := cW_sum_range hlin (fun n : ℕ => (z - c) ^ n) (coef k c R) hcL N
      have heq : (fun x : Ω => ‖cW W a (k z) x - ∑ n ∈ Finset.range N, (z - c) ^ n * A n x‖ₑ)
          =ᵐ[μ] fun x : Ω => ‖cW W a (fun u : ℝ => k z u -
            ∑ n ∈ Finset.range N, (z - c) ^ n * coef k c R n u) x‖ₑ := by
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1, hx2]
      rw [lintegral_congr_ae heq]
      refine (lintegral_enorm_cW_le hW a (hkz.sub hS)).trans ?_
      have hb := eLpNorm_le_of_le_dom (f := fun u : ℝ => k z u -
          ∑ n ∈ Finset.range N, (z - c) ^ n * coef k c R n u) (hkz.sub hS).aestronglyMeasurable
        (by positivity : (0 : ℝ) ≤ 2 * (1 / 2) ^ N) (fun (u : ℝ) (hu : 0 < u) =>
          norm_sub_sum_coef_le hR hu (hk_hol u hu)
            (fun (w : ℂ) (hw : w ∈ sphere c R) => hk_dom w (hsph hw) u hu) hz N)
      rw [ofReal_two_mul_half_pow] at hb
      calc 2 * eLpNorm (fun u : ℝ => k z u - ∑ n ∈ Finset.range N, (z - c) ^ n * coef k c R n u) 2
            (volume.restrict (Ioi (0 : ℝ))) ≤ 2 * (2 * 2⁻¹ ^ N * E) := by gcongr
        _ = 4 * E * 2⁻¹ ^ N := by ring
    -- the tails of the series are small
    have htail : ∀ x : Ω, ∑' n : ℕ, ‖A n x‖ₑ * ENNReal.ofReal (ρ ^ n) < ∞ → ∀ N : ℕ,
        ‖∑ n ∈ Finset.range N, (z - c) ^ n * A n x - ∑' n : ℕ, (z - c) ^ n * A n x‖ₑ ≤
          ∑' n : ℕ, ‖A (n + N) x‖ₑ * ENNReal.ofReal (ρ ^ (n + N)) := by
      intro x hx N
      have hF : Summable (fun n : ℕ => (z - c) ^ n * A n x) :=
        Summable.of_norm_bounded (hsumm x hx) (fun n : ℕ => by
          rw [norm_mul, norm_pow, mul_comm]; gcongr)
      rw [← hF.sum_add_tsum_nat_add N, sub_add_cancel_left, eNorm_neg]
      refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun n : ℕ => ?_)
      rw [eNorm_mul, mul_comm]
      gcongr
      rw [← ofReal_norm, norm_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hzc.le _)
    have hG'm : Measurable fun x : Ω => ∑' n : ℕ, (z - c) ^ n * A n x :=
      Measurable.tsum fun n : ℕ => measurable_const.mul (hAm n)
    have hbound : ∀ N : ℕ, ∫⁻ (x : Ω), ‖cW W a (k z) x - ∑' n : ℕ, (z - c) ^ n * A n x‖ₑ ∂μ ≤
        8 * E * 2⁻¹ ^ N := by
      intro N
      calc ∫⁻ (x : Ω), ‖cW W a (k z) x - ∑' n : ℕ, (z - c) ^ n * A n x‖ₑ ∂μ
          ≤ ∫⁻ (x : Ω), (‖cW W a (k z) x - ∑ n ∈ Finset.range N, (z - c) ^ n * A n x‖ₑ +
              ∑' n : ℕ, ‖A (n + N) x‖ₑ * ENNReal.ofReal (ρ ^ (n + N))) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hsum_ae] with x hx
            calc ‖cW W a (k z) x - ∑' n : ℕ, (z - c) ^ n * A n x‖ₑ
                = ‖(cW W a (k z) x - ∑ n ∈ Finset.range N, (z - c) ^ n * A n x) +
                    (∑ n ∈ Finset.range N, (z - c) ^ n * A n x -
                      ∑' n : ℕ, (z - c) ^ n * A n x)‖ₑ := by
                  rw [sub_add_sub_cancel]
              _ ≤ _ := eNorm_add_le _ _
              _ ≤ _ := by gcongr; exact htail x hx N
        _ = ∫⁻ (x : Ω), ‖cW W a (k z) x - ∑ n ∈ Finset.range N, (z - c) ^ n * A n x‖ₑ ∂μ +
              ∫⁻ (x : Ω), ∑' n : ℕ, ‖A (n + N) x‖ₑ * ENNReal.ofReal (ρ ^ (n + N)) ∂μ :=
            lintegral_add_left (((measurable_cW hW a _).sub
              (Finset.measurable_sum _ fun (n : ℕ) (_ : n ∈ Finset.range N) =>
                measurable_const.mul (hAm n))).eNorm) _
        _ ≤ 4 * E * 2⁻¹ ^ N + 4 * E * 2⁻¹ ^ N := add_le_add (hdiff N) (hT N)
        _ = 8 * E * 2⁻¹ ^ N := by ring
    have hlim : Tendsto (fun N : ℕ => 8 * E * (2 : ℝ≥0∞)⁻¹ ^ N) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
        (Or.inr (ENNReal.mul_ne_top (by norm_num) hE) : (0 : ℝ≥0∞) ≠ 0 ∨ 8 * E ≠ ∞)
      simpa using h
    have hzero : ∫⁻ (x : Ω), ‖cW W a (k z) x - ∑' n : ℕ, (z - c) ^ n * A n x‖ₑ ∂μ = 0 :=
      le_antisymm (ge_of_tendsto' hlim hbound) bot_le
    have := (lintegral_eq_zero_iff ((measurable_cW hW a _).sub hG'm).eNorm).1 hzero
    filter_upwards [this] with x hx
    have hx' : ‖cW W a (k z) x - ∑' n : ℕ, (z - c) ^ n * A n x‖ₑ = 0 := hx
    rw [eNorm_eq_zero, sub_eq_zero] at hx'
    exact hx'.symm

end Local

end

/-! ## Regularization -/

/-- **Regularization.** Let the functions `X z` (`z ∈ U`) be measurable for the σ-algebra of `Ω`,
and suppose that every point of `U` has a disc on which `X` has a version that is `L`-almost
surely holomorphic (`L` a filter with the countable intersection property, e.g. `ae μ`; the local
versions need not be measurable). Then `X` has a version on `U` that is `L`-almost surely
holomorphic and jointly measurable in `(x, z)`: `G z x = lim_n X (q n z) x` for simple functions
`q n` with values in `U` converging to the identity, so only countably many values `X q` are
used. -/
theorem regularize {Ω : Type*} [MeasurableSpace Ω] (L : Filter Ω) [CountableInterFilter L]
    {U : Set ℂ} (hU : IsOpen U) (X : ℂ → Ω → ℂ) (hX : ∀ z ∈ U, Measurable (X z))
    (hloc : ∀ c ∈ U, ∃ ε : ℝ, 0 < ε ∧ ball c ε ⊆ U ∧ ∃ G' : ℂ → Ω → ℂ,
      (∀ᶠ (x : Ω) in L, DifferentiableOn ℂ (fun z : ℂ => G' z x) (ball c ε)) ∧
      ∀ z ∈ ball c ε, G' z =ᶠ[L] X z) :
    ∃ G : ℂ → Ω → ℂ, Measurable (fun p : Ω × ℂ => G p.2 p.1) ∧
      (∀ᶠ (x : Ω) in L, DifferentiableOn ℂ (fun z : ℂ => G z x) U) ∧ ∀ z ∈ U, G z =ᶠ[L] X z := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun (_ : ℂ) (_ : Ω) => 0, measurable_const,
      Eventually.of_forall fun _ : Ω => differentiableOn_empty,
      fun (z : ℂ) (hz : z ∈ (∅ : Set ℂ)) => absurd hz (notMem_empty z)⟩
  -- a non-dependent choice of the local versions
  have hloc' : ∀ c : ℂ, ∃ ε : ℝ, ∃ G' : ℂ → Ω → ℂ, c ∈ U → (0 < ε ∧ ball c ε ⊆ U ∧
      (∀ᶠ (x : Ω) in L, DifferentiableOn ℂ (fun z : ℂ => G' z x) (ball c ε)) ∧
      ∀ z ∈ ball c ε, G' z =ᶠ[L] X z) := by
    intro c
    by_cases hc : c ∈ U
    · obtain ⟨ε, hε, hεU, G', h1, h2⟩ := hloc c hc
      exact ⟨ε, G', fun _ : c ∈ U => ⟨hε, hεU, h1, h2⟩⟩
    · exact ⟨1, fun (_ : ℂ) (_ : Ω) => 0, fun h : c ∈ U => absurd h hc⟩
  choose ε G' hG' using hloc'
  -- a countable subcover
  obtain ⟨t, htU, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U)
    (f := fun c : ℂ => ball c (ε c))
    (fun (c : ℂ) (hc : c ∈ U) => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c (hG' c hc).1))
  -- simple approximations of the identity with values in `U`
  let q : ℕ → SimpleFunc ℂ ℂ := fun n : ℕ =>
    SimpleFunc.approxOn (id : ℂ → ℂ) measurable_id U y₀ hy₀ n
  have hqU : ∀ (n : ℕ) (z : ℂ), q n z ∈ U := fun (n : ℕ) (z : ℂ) =>
    SimpleFunc.approxOn_mem measurable_id hy₀ n z
  have hqlim : ∀ z ∈ U, Tendsto (fun n : ℕ => q n z) atTop (𝓝 z) := fun (z : ℂ) (hz : z ∈ U) =>
    SimpleFunc.tendsto_approxOn measurable_id hy₀ (subset_closure hz)
  set Q : Set ℂ := ⋃ n : ℕ, Set.range (q n) with hQ_def
  have hQc : Q.Countable := Set.countable_iUnion fun n : ℕ => (q n).finite_range.countable
  have hqQ : ∀ (n : ℕ) (z : ℂ), q n z ∈ Q := fun (n : ℕ) (z : ℂ) =>
    mem_iUnion.2 ⟨n, mem_range_self z⟩
  -- the good event
  have hgood : ∀ᶠ (x : Ω) in L, ∀ c ∈ t, DifferentiableOn ℂ (fun z : ℂ => G' c z x) (ball c (ε c)) ∧
      ∀ v ∈ Q, v ∈ ball c (ε c) → G' c v x = X v x := by
    rw [eventually_countable_ball htc]
    intro c hct
    have hcU := htU hct
    refine (hG' c hcU).2.2.1.and ?_
    rw [eventually_countable_ball hQc]
    intro v _
    by_cases hv : v ∈ ball c (ε c)
    · filter_upwards [(hG' c hcU).2.2.2 v hv] with x hx _ using hx
    · exact Eventually.of_forall fun (x : Ω) (h : v ∈ ball c (ε c)) => absurd h hv
  -- the regularized version
  let G : ℂ → Ω → ℂ := fun (z : ℂ) (x : Ω) =>
    if z ∈ U then limUnder atTop (fun n : ℕ => X (q n z) x) else 0
  have key : ∀ᶠ (x : Ω) in L, ∀ c ∈ t, ∀ z ∈ ball c (ε c), G z x = G' c z x := by
    filter_upwards [hgood] with x hx
    intro c hct z hz
    have hcU := htU hct
    have hzU : z ∈ U := (hG' c hcU).2.1 hz
    obtain ⟨hdiff, heq⟩ := hx c hct
    have hcont : ContinuousAt (fun w : ℂ => G' c w x) z :=
      (hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
    have hq := hqlim z hzU
    have h1 : Tendsto (fun n : ℕ => G' c (q n z) x) atTop (𝓝 (G' c z x)) := hcont.tendsto.comp hq
    have h2 : ∀ᶠ (n : ℕ) in atTop, G' c (q n z) x = X (q n z) x := by
      filter_upwards [hq.eventually (isOpen_ball.mem_nhds hz)] with n hn
      exact heq _ (hqQ n z) hn
    have h3 : Tendsto (fun n : ℕ => X (q n z) x) atTop (𝓝 (G' c z x)) := h1.congr' h2
    show (if z ∈ U then limUnder atTop (fun n : ℕ => X (q n z) x) else 0) = G' c z x
    rw [ite_eq_left hzU]
    exact h3.limUnder_eq
  refine ⟨G, ?_, ?_, ?_⟩
  · -- joint measurability
    have hYm : ∀ n : ℕ, Measurable (fun p : Ω × ℂ => X (q n p.2) p.1) := by
      intro n
      let X' : ℂ → Ω × ℂ → ℂ := fun (v : ℂ) (p : Ω × ℂ) => if v ∈ U then X v p.1 else 0
      have hX' : ∀ v : ℂ, Measurable (X' v) := by
        intro v
        by_cases hv : v ∈ U
        · simp only [X', hv, ite_true]
          exact (hX v hv).comp measurable_fst
        · simp only [X', hv, ite_false]
          exact measurable_const
      have := ((q n).comp Prod.snd measurable_snd).measurable_bind X' hX'
      convert this using 1
      funext p
      simp [X', hqU n p.2]
    have hlimm : Measurable (fun p : Ω × ℂ => limUnder atTop (fun n : ℕ => X (q n p.2) p.1)) :=
      (StronglyMeasurable.limUnder fun n : ℕ => (hYm n).stronglyMeasurable).measurable
    exact Measurable.ite (measurable_snd hU.measurableSet) hlimm measurable_const
  · -- almost sure holomorphy
    filter_upwards [key, hgood] with x hx hx'
    intro z hzU
    obtain ⟨c, hct, hzc⟩ := mem_iUnion₂.1 (hcover hzU)
    have hdiff := (hx' c hct).1
    have hev : (fun w : ℂ => G w x) =ᶠ[𝓝 z] fun w : ℂ => G' c w x := by
      filter_upwards [isOpen_ball.mem_nhds hzc] with w hw using hx c hct w hw
    exact ((hdiff.differentiableAt (isOpen_ball.mem_nhds hzc)).congr_of_eventuallyEq
      hev).differentiableWithinAt
  · -- version
    intro z hzU
    obtain ⟨c, hct, hzc⟩ := mem_iUnion₂.1 (hcover hzU)
    filter_upwards [key, (hG' c (htU hct)).2.2.2 z hzc] with x hx1 hx2
    rw [hx1 c hct z hzc, hx2]

end LocalSigns.AnalyticVersion

namespace LocalSigns

open MeasureTheory Set Metric

/-- `AnalyticVersion` from the almost sure linearity of white noises. -/
theorem analyticVersion_of_linNoise
    (hlin : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ)
      (W : Fin K → (ℝ → ℝ) → Ω → ℝ), IsProbabilityMeasure μ → IsWhiteNoise μ K W →
      ∀ a : Fin K, AnalyticVersion.LinNoise μ W a) :
    AnalyticVersion := by
  intro Ω mΩ μ hμ K W hW a U hU k hk_meas hk_hol hk_dom
  -- local versions (the sub-σ-algebra `m` is not yet in scope)
  have hloc : ∀ c ∈ U, ∃ ε : ℝ, 0 < ε ∧ ball c ε ⊆ U ∧ ∃ G' : ℂ → Ω → ℂ,
      (∀ᵐ (x : Ω) ∂μ, DifferentiableOn ℂ (fun z : ℂ => G' z x) (ball c ε)) ∧
      ∀ z ∈ ball c ε, G' z =ᵐ[μ] cW W a (k z) := by
    intro c hc
    obtain ⟨r, hr, g, hg, hdom⟩ := hk_dom c hc
    obtain ⟨r', hr', hr'U⟩ := Metric.isOpen_iff.1 hU c hc
    have hR : 0 < min r r' / 2 := by positivity
    have hRr : closedBall c (min r r' / 2) ⊆ ball c r :=
      closedBall_subset_ball (by linarith [min_le_left r r', lt_min hr hr'])
    have hRU : closedBall c (min r r' / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith [min_le_right r r', lt_min hr hr'])).trans hr'U
    obtain ⟨G', h1, h2⟩ := AnalyticVersion.localVersion hW a (hlin Ω μ K W hμ hW a) k c hR
      (fun (w : ℂ) (hw : w ∈ closedBall c (min r r' / 2)) => hk_meas w (hRU hw))
      (fun (u : ℝ) (hu : 0 < u) => (hk_hol u hu).mono hRU) g hg
      (fun (w : ℂ) (hw : w ∈ closedBall c (min r r' / 2)) (u : ℝ) (hu : 0 < u) =>
        hdom w (hRr hw) u hu)
    exact ⟨min r r' / 2 / 2, by positivity,
      (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU), G', h1, h2⟩
  intro m _hm hmeas
  have hXm : ∀ z ∈ U, Measurable[m] (cW W a (k z)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hmeas z hz
    exact (Complex.measurable_ofReal.comp h1).add
      (measurable_const.mul (Complex.measurable_ofReal.comp h2))
  obtain ⟨G, hGm, hGd, hGv⟩ :=
    @AnalyticVersion.regularize Ω m (ae μ) _ U hU (fun z : ℂ => cW W a (k z)) hXm hloc
  exact ⟨G, hGm, hGd, hGv⟩

/-- **Round 3a, `AnalyticVersion.lean`.** Analytic versions of white-noise integrals of
holomorphic kernel families, jointly measurable for `m ⊗ Borel(ℂ)`. Only the almost sure
linearity part of `WhiteNoiseGaussianProcess` is used. -/
theorem analyticVersion (hgp : WhiteNoiseGaussianProcess) : AnalyticVersion :=
  analyticVersion_of_linNoise fun (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (K : ℕ)
    (W : Fin K → (ℝ → ℝ) → Ω → ℝ) (_ : IsProbabilityMeasure μ) (hW : IsWhiteNoise μ K W)
    (a : Fin K) => (hgp Ω μ K W hW).2.1 a

/-- `AnalyticVersion` without hypotheses: the linearity is derived from `IsWhiteNoise`
(`AnalyticVersion.linNoise_of_isWhiteNoise`). -/
theorem analyticVersion_of_isWhiteNoise : AnalyticVersion :=
  analyticVersion_of_linNoise fun (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (K : ℕ)
    (W : Fin K → (ℝ → ℝ) → Ω → ℝ) (_ : IsProbabilityMeasure μ) (hW : IsWhiteNoise μ K W)
    (a : Fin K) => AnalyticVersion.linNoise_of_isWhiteNoise hW a

end LocalSigns
