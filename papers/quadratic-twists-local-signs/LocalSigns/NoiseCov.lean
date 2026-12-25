import LocalSigns.Interfaces3
import LocalSigns.MeanSquare

/-!
# Round 3a of stage 3: covariances of the noise and of the prime sums

Proved here (targets of `Interfaces3.lean`, in this order):

* `noiseCovFormula : NoiseCovFormula`. For `u > 0`, `k_z(u) k_w(u)` is the difference of the two
  Frullani integrands `(e^{-(z+w)u} - e^{-(z+1)u})/u` and `(e^{-(1+w)u} - e^{-2u})/u`. The complex
  Frullani integral `∫_0^∞ (e^{-αu} - e^{-βu})/u du = log β - log α` (`Re α, Re β > 0`,
  `integral_frul`) is obtained by differentiating in `β` under the integral sign (the derivative is
  `∫ e^{-βu} du = 1/β`, `hasDerivAt_integral_frul`) and comparing with the principal logarithm on
  the half-plane `Re β > 0` (mean value inequality with zero derivative). Integrability comes from
  `|e^{-αu} - e^{-βu}| ≤ u e^{-cu} |β - α|`, `c = min(Re α, Re β)`. The conjugated version follows
  from `conj k_w = k_{w̄}` on the real axis.
* `noiseKernelBound : NoiseKernelBound`. `|k_z|² = |k_z k_{z̄}|`, which is integrable by the above;
  `‖k_z‖² = Re logCov z z̄ = 2 log|z+1| - log(2 Re z) - log 2`.
* `arithCovariance : ArithCovariance`. Per prime, `h_p(z) conj h_p(w)` is the signed sum of
  `p^{-1-s}` at the four arguments `s = a(z+w̄), a(z+1), a(1+w̄), 2a`, all of real part `2a`
  (`hcoef_mul_hcoef`, `conj_hcoef`). For each argument, the truncated prime sum minus `δ log(1/s)`
  tends to `G(0)` uniformly (`single_lim`): `G` is the holomorphic remainder given by `orth₁`
  (resp. `orth₂`), continuous at `0`, and the tail beyond `Y ≥ 1` is at most
  `H² Y^{-2a}/(2a)` (`tail_bound`, by telescoping `(x+1)^{-1-σ} ≤ (x^{-σ} - (x+1)^{-σ})/σ`). The
  four values `G(0)` and the four `log a` cancel (`four_lim`, `log_one_div_mul`).
* `derivSecondMoment : DerivSecondMoment`. The derivative is `HasDerivAt.const_cpow` along
  `s ↦ 1 + s i`. The second moment is expanded with `meanSquare_le`, `sq_part_le` and
  `nonsq_part_le` of `MeanSquare.lean`. Square products of primes are diagonal; the diagonal is
  at most `H² a ∑_p log p p^{-1-a} ≤ H² log 4 (1 + a) ≤ 4H²` (`sum_log_div_le`, after
  `(a log p) p^{-a} ≤ 1`). The off-diagonal is at most
  `max(C₀,0) L X^{-9/10} (2 H Y²)² ≤ 4 max(C₀,0) H² L X^{-2/5} ≤ 10 max(C₀,0) H²`, using
  `|∂_t h_p| p ≤ 2p`, `Y⁴ ≤ X^{1/2}` and `log X ≤ (5/2) X^{2/5}`.

Helper declarations are in the namespace `LocalSigns.NoiseCov`.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology

noncomputable section

namespace NoiseCov

/-- The Frullani integrand `(e^{-αu} - e^{-βu}) / u`. -/
def frul (α β : ℂ) (u : ℝ) : ℂ := (Complex.exp (-(α * u)) - Complex.exp (-(β * u))) / (u : ℂ)

lemma norm_cexp_sub_le (α β : ℂ) (c : ℝ) (hα : c ≤ α.re) (hβ : c ≤ β.re) (u : ℝ) (hu : 0 ≤ u) :
    ‖Complex.exp (-(α * u)) - Complex.exp (-(β * u))‖ ≤ u * Real.exp (-c * u) * ‖β - α‖ := by
  have hs : Convex ℝ {γ : ℂ | c ≤ γ.re} := convex_halfSpace_re_ge c
  have key := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun γ : ℂ => Complex.exp (-(γ * u)))
    (f' := fun γ : ℂ => Complex.exp (-(γ * u)) * (-(u : ℂ)))
    (C := u * Real.exp (-c * u)) ?_ ?_ (show α ∈ {γ : ℂ | c ≤ γ.re} from hα)
    (show β ∈ {γ : ℂ | c ≤ γ.re} from hβ)
  · rw [norm_sub_rev]; exact key
  · intro γ _
    exact (((hasDerivAt_id γ).mul_const (u : ℂ)).neg.cexp.congr_deriv (by simp)).hasDerivWithinAt
  · intro γ hγ
    simp only [mem_ofPred_eq] at hγ
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hu, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hu
    apply Real.exp_le_exp.mpr
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith

lemma norm_frul_le (α β : ℂ) (c : ℝ) (hα : c ≤ α.re) (hβ : c ≤ β.re) (u : ℝ) (hu : 0 < u) :
    ‖frul α β u‖ ≤ ‖β - α‖ * Real.exp (-c * u) := by
  rw [frul, norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_le_iff₀ hu]
  calc _ ≤ u * Real.exp (-c * u) * ‖β - α‖ := norm_cexp_sub_le α β c hα hβ u hu.le
    _ = _ := by ring

lemma continuousOn_frul (α β : ℂ) : ContinuousOn (frul α β) (Ioi (0 : ℝ)) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hu)

lemma integrableOn_frul (α β : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) :
    IntegrableOn (frul α β) (Ioi (0 : ℝ)) := by
  set c : ℝ := min α.re β.re
  have hc : 0 < c := lt_min hα hβ
  have hg : IntegrableOn (fun u : ℝ => ‖β - α‖ * Real.exp (-c * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).const_mul _
  refine Integrable.mono' hg ((continuousOn_frul α β).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  exact norm_frul_le α β c (min_le_left _ _) (min_le_right _ _) u hu

lemma integral_cexp_neg (β : ℂ) (hβ : 0 < β.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(β * u)) = β⁻¹ := by
  have h := integral_exp_mul_complex_Ioi (a := -β) (by simpa using hβ) 0
  simp only [neg_mul] at h
  rw [h]
  simp

/-- The derivative of the Frullani integral in `β`. -/
lemma hasDerivAt_integral_frul (α β₀ : ℂ) (hα : 0 < α.re) (hβ₀ : 0 < β₀.re) :
    HasDerivAt (fun β : ℂ => ∫ u in Ioi (0 : ℝ), frul α β u) β₀⁻¹ β₀ := by
  set ε : ℝ := β₀.re / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hball : ∀ β ∈ Metric.ball β₀ ε, ε < β.re := by
    intro β hβ
    rw [Metric.mem_ball, dist_eq_norm] at hβ
    have h1 := Complex.abs_re_le_norm (β - β₀)
    rw [sub_re] at h1
    have := (abs_lt.mp (h1.trans_lt hβ)).1
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (β : ℂ) (u : ℝ) => frul α β u) (x₀ := β₀)
    (F' := fun (β : ℂ) (u : ℝ) => Complex.exp (-(β * u)))
    (bound := fun u : ℝ => Real.exp (-ε * u))
    (Metric.ball_mem_nhds β₀ hε0)
    (Eventually.of_forall fun β => (continuousOn_frul α β).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_frul α β₀ hα hβ₀)
    ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
    ?_ (exp_neg_integrableOn_Ioi 0 hε0) ?_
  · rw [integral_cexp_neg β₀ hβ₀] at key
    exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu β hβ => ?_)
    have hu' : (0 : ℝ) < u := hu
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have := hball β hβ
    nlinarith
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu β _ => ?_)
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    have h1 : HasDerivAt (fun γ : ℂ => Complex.exp (-(γ * u)))
        (Complex.exp (-(β * u)) * (-(u : ℂ))) β :=
      ((hasDerivAt_id β).mul_const (u : ℂ)).neg.cexp.congr_deriv (by simp)
    have h2 := (h1.const_sub (Complex.exp (-(α * u)))).div_const (u : ℂ)
    have h3 : -(Complex.exp (-(β * u)) * -(u : ℂ)) / (u : ℂ) = Complex.exp (-(β * u)) := by
      field_simp
    rw [h3] at h2
    exact h2

/-- **Complex Frullani integral.** For `Re α, Re β > 0`,
`∫_0^∞ (e^{-αu} - e^{-βu}) / u du = log β - log α` (principal branch). -/
lemma integral_frul (α β : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) :
    ∫ u in Ioi (0 : ℝ), frul α β u = Complex.log β - Complex.log α := by
  set H : ℂ → ℂ := fun γ => (∫ u in Ioi (0 : ℝ), frul α γ u) - (Complex.log γ - Complex.log α)
  have hderiv : ∀ γ ∈ {γ : ℂ | 0 < γ.re}, HasDerivWithinAt H 0 {γ : ℂ | 0 < γ.re} γ := by
    intro γ hγ
    have hγ' : (0 : ℝ) < γ.re := hγ
    have h1 := hasDerivAt_integral_frul α γ hα hγ'
    have h2 : HasDerivAt Complex.log γ⁻¹ γ :=
      Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hγ'))
    have h3 := h1.sub (h2.sub_const (Complex.log α))
    rw [sub_self] at h3
    exact h3.hasDerivWithinAt
  have hconst := (convex_halfSpace_re_gt (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (fun _ _ => by rw [norm_zero]) (show α ∈ {γ : ℂ | 0 < γ.re} from hα)
    (show β ∈ {γ : ℂ | 0 < γ.re} from hβ)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hHα : H α = 0 := by
    simp only [H, frul, sub_self, zero_div, integral_zero]
  rw [hHα] at hconst
  simp only [H, sub_eq_zero] at hconst
  exact hconst

/-- `k_z(u) k_w(u)` as a difference of two Frullani integrands, for `u > 0`. -/
lemma noiseKernel_mul (z w : ℂ) (u : ℝ) (hu : 0 < u) :
    noiseKernel z u * noiseKernel w u = frul (z + w) (z + 1) u - frul (1 + w) 2 u := by
  have hsq : (Real.sqrt u : ℂ) * (Real.sqrt u : ℂ) = (u : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu.le]
  have e1 : Complex.exp (-(z * u)) * Complex.exp (-(w * u)) = Complex.exp (-((z + w) * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-(z * u)) * Complex.exp (-(u : ℂ)) = Complex.exp (-((z + 1) * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp (-(u : ℂ)) * Complex.exp (-(w * u)) = Complex.exp (-((1 + w) * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e4 : Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ)) = Complex.exp (-(2 * u)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc noiseKernel z u * noiseKernel w u
      = ((Complex.exp (-(z * u)) - Complex.exp (-(u : ℂ))) *
          (Complex.exp (-(w * u)) - Complex.exp (-(u : ℂ)))) / (u : ℂ) := by
        rw [noiseKernel, noiseKernel, div_mul_div_comm, hsq]
    _ = (Complex.exp (-(z * u)) * Complex.exp (-(w * u)) -
          Complex.exp (-(z * u)) * Complex.exp (-(u : ℂ)) -
          Complex.exp (-(u : ℂ)) * Complex.exp (-(w * u)) +
          Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ))) / (u : ℂ) := by ring
    _ = frul (z + w) (z + 1) u - frul (1 + w) 2 u := by
        rw [e1, e2, e3, e4, frul, frul]; ring

lemma conj_noiseKernel (w : ℂ) (u : ℝ) :
    (starRingEnd ℂ) (noiseKernel w u) = noiseKernel ((starRingEnd ℂ) w) u := by
  simp only [noiseKernel, map_div₀, map_sub, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_ofReal]

lemma integrableOn_noiseKernel_mul (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ => noiseKernel z u * noiseKernel w u) (Ioi (0 : ℝ)) := by
  refine ((integrableOn_frul (z + w) (z + 1) (by simp; linarith) (by simp; linarith)).sub
    (integrableOn_frul (1 + w) 2 (by simp; linarith) (by simp))).congr_fun ?_ measurableSet_Ioi
  intro u hu
  exact (noiseKernel_mul z w u hu).symm

lemma integral_noiseKernel_mul (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    ∫ u in Ioi (0 : ℝ), noiseKernel z u * noiseKernel w u = logCov z w := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun u (hu : u ∈ Ioi (0 : ℝ)) => noiseKernel_mul z w u (mem_Ioi.mp hu)),
    integral_sub (integrableOn_frul (z + w) (z + 1) (by simp; linarith) (by simp; linarith))
      (integrableOn_frul (1 + w) 2 (by simp; linarith) (by simp)),
    integral_frul _ _ (by simp; linarith) (by simp; linarith),
    integral_frul _ _ (by simp; linarith) (by simp), logCov]
  ring

end NoiseCov

open NoiseCov

/-- **The covariance of the noise kernels.** -/
theorem noiseCovFormula : NoiseCovFormula := by
  intro z w hz hw
  have hw' : 0 < ((starRingEnd ℂ) w).re := by simpa using hw
  refine ⟨?_, integral_noiseKernel_mul z w hz hw⟩
  simp_rw [conj_noiseKernel]
  exact integral_noiseKernel_mul z _ hz hw'

namespace NoiseCov

lemma aestronglyMeasurable_noiseKernel (z : ℂ) :
    AEStronglyMeasurable (noiseKernel z) (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'

lemma norm_sq_noiseKernel (z : ℂ) (u : ℝ) :
    ‖noiseKernel z u‖ ^ (2 : ℕ) = ‖noiseKernel z u * noiseKernel ((starRingEnd ℂ) z) u‖ := by
  rw [← conj_noiseKernel, norm_mul, Complex.norm_conj, sq]

lemma integral_norm_sq_noiseKernel (z : ℂ) (hz : 0 < z.re) :
    (∫ u in Ioi (0 : ℝ), ‖noiseKernel z u‖ ^ (2 : ℕ)) = (logCov z ((starRingEnd ℂ) z)).re := by
  have h := (noiseCovFormula z z hz hz).1
  have h2 : (fun u : ℝ => noiseKernel z u * (starRingEnd ℂ) (noiseKernel z u)) =
      fun u : ℝ => ((‖noiseKernel z u‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    funext u
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [h2, integral_complex_ofReal] at h
  rw [← h, Complex.ofReal_re]

end NoiseCov

/-- **The norm of the noise kernel.** -/
theorem noiseKernelBound : NoiseKernelBound := by
  refine ⟨fun z hz => ?_, fun η hη => ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_noiseKernel z)]
    have hz' : 0 < ((starRingEnd ℂ) z).re := by simpa using hz
    have := (integrableOn_noiseKernel_mul z _ hz hz').norm
    simp_rw [norm_sq_noiseKernel]
    exact this
  · set K : ℝ := -Real.log (2 * η) - Real.log 2
    refine ⟨2 + |K|, fun z hz => ?_⟩
    have hz0 : 0 < z.re := lt_of_lt_of_le hη hz
    rw [integral_norm_sq_noiseKernel z hz0]
    have hre : (logCov z ((starRingEnd ℂ) z)).re =
        2 * Real.log ‖z + 1‖ - Real.log (2 * z.re) - Real.log 2 := by
      simp only [logCov, sub_re, add_re, Complex.log_re]
      have e1 : ‖1 + (starRingEnd ℂ) z‖ = ‖z + 1‖ := by
        rw [← Complex.norm_conj (z + 1), map_add, map_one, add_comm]
      have e2 : ‖z + (starRingEnd ℂ) z‖ = 2 * z.re := by
        rw [Complex.add_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [e1, e2, Complex.norm_two]
      ring
    rw [hre]
    have hz1 : 0 < ‖z + 1‖ := by
      rw [norm_pos_iff]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hlog1 : Real.log ‖z + 1‖ ≤ Real.log (2 + ‖z‖) := by
      apply Real.log_le_log hz1
      have := norm_add_le z 1
      rw [norm_one] at this
      linarith
    have hlog2 : Real.log (2 * η) ≤ Real.log (2 * z.re) :=
      Real.log_le_log (by positivity) (by linarith)
    have hL : 0 ≤ Real.log (2 + ‖z‖) :=
      Real.log_nonneg (by linarith [norm_nonneg z])
    have hK : K ≤ |K| := le_abs_self K
    have hKL : 0 ≤ |K| * Real.log (2 + ‖z‖) := mul_nonneg (abs_nonneg K) hL
    nlinarith

/-! ## The arithmetic covariances (5.5) -/

namespace NoiseCov

/-- `(x+1)^{-1-σ} ≤ (x^{-σ} - (x+1)^{-σ}) / σ` for `x, σ > 0`. -/
lemma rpow_step_le (x σ : ℝ) (hx : 0 < x) (hσ : 0 < σ) :
    (x + 1) ^ (-1 - σ) ≤ (x ^ (-σ) - (x + 1) ^ (-σ)) / σ := by
  have hx1 : 0 < x + 1 := by linarith
  rw [Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx1]
  set A : ℝ := Real.exp (Real.log (x + 1) * (-σ)) with hA_def
  have hA : 0 < A := Real.exp_pos _
  have h1 : Real.exp (Real.log (x + 1) * (-1 - σ)) = A / (x + 1) := by
    rw [show Real.log (x + 1) * (-1 - σ) = Real.log (x + 1) * (-σ) + -Real.log (x + 1) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hx1, div_eq_mul_inv]
  have hlog : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / (x + 1) by positivity)
    rw [Real.log_div hx.ne' hx1.ne'] at h
    have : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
    linarith
  have h2 : Real.exp (Real.log x * (-σ)) = A * Real.exp (σ * (Real.log (x + 1) - Real.log x)) := by
    rw [hA_def, ← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (σ * (Real.log (x + 1) - Real.log x))
  rw [h1, h2, le_div_iff₀ hσ]
  calc A / (x + 1) * σ = A * (σ * (1 / (x + 1))) := by ring
    _ ≤ A * (σ * (Real.log (x + 1) - Real.log x)) := by gcongr
    _ ≤ A * (Real.exp (σ * (Real.log (x + 1) - Real.log x)) - 1) := by gcongr; linarith
    _ = _ := by ring

/-- Partial sums of the tail `∑_{n > Y} n^{-1-σ}`. -/
lemma tail_partial_le (σ : ℝ) (hσ : 0 < σ) (Y : ℕ) (hY : 1 ≤ Y) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i + (Y + 1) : ℕ) : ℝ) ^ (-1 - σ) ≤ (Y : ℝ) ^ (-σ) / σ := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((i + (Y + 1) : ℕ) : ℝ) ^ (-1 - σ) ≤
      ((Y : ℝ) ^ (-σ) - ((N + Y : ℕ) : ℝ) ^ (-σ)) / σ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hpos : (0 : ℝ) < ((N + Y : ℕ) : ℝ) := by
        have : 1 ≤ N + Y := by omega
        exact_mod_cast this
      have hstep := rpow_step_le ((N + Y : ℕ) : ℝ) σ hpos hσ
      have e1 : ((N + (Y + 1) : ℕ) : ℝ) = ((N + Y : ℕ) : ℝ) + 1 := by push_cast; ring
      have e2 : ((N + 1 + Y : ℕ) : ℝ) = ((N + Y : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e1, e2]
      calc _ ≤ ((Y : ℝ) ^ (-σ) - ((N + Y : ℕ) : ℝ) ^ (-σ)) / σ +
            (((N + Y : ℕ) : ℝ) ^ (-σ) - (((N + Y : ℕ) : ℝ) + 1) ^ (-σ)) / σ := add_le_add ih hstep
        _ = _ := by ring
  have hN : 0 ≤ ((N + Y : ℕ) : ℝ) ^ (-σ) / σ := by positivity
  calc _ ≤ _ := key N
    _ ≤ (Y : ℝ) ^ (-σ) / σ := by rw [sub_div]; linarith

/-- The tail of the prime sum `∑_p c_p p^{-1-s}` beyond `Y`. -/
lemma tail_bound (c : ℕ → ℂ) (Hc : ℝ) (hc : ∀ p : ℕ, p.Prime → ‖c p‖ ≤ Hc) (Y : ℕ) (hY : 1 ≤ Y)
    (s : ℂ) (hs : 0 < s.re) :
    ‖(∑' p : Nat.Primes, c p / (p : ℂ) ^ (1 + s)) -
        ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + s)‖ ≤
      Hc * (Y : ℝ) ^ (-s.re) / s.re := by
  set σ : ℝ := s.re with hσ_def
  set k : ℕ := Y + 1 with hk
  set f : ℕ → ℂ := fun n => if n.Prime then c n / (n : ℂ) ^ (1 + s) else 0 with hf_def
  have hHc : 0 ≤ Hc := (norm_nonneg _).trans (hc 2 Nat.prime_two)
  set g : ℕ → ℝ := fun i => Hc * ((i + k : ℕ) : ℝ) ^ (-1 - σ) with hg_def
  have hg0 : ∀ i : ℕ, 0 ≤ g i := fun i => by positivity
  have hgpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, g i ≤ Hc * (Y : ℝ) ^ (-σ) / σ := by
    intro N
    rw [← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tail_partial_le σ hs Y hY N) hHc
  have hgs : Summable g := summable_of_sum_range_le hg0 hgpart
  have hfg : ∀ i : ℕ, ‖f (i + k)‖ ≤ g i := by
    intro i
    simp only [hf_def, hg_def]
    split_ifs with hp
    · have hpos : 0 < i + k := by omega
      rw [norm_div, Complex.norm_natCast_cpow_of_pos hpos, div_le_iff₀ (by positivity)]
      have hre : (1 + s).re = 1 + σ := by simp [hσ_def]
      rw [hre, mul_assoc, ← Real.rpow_add (by exact_mod_cast hpos)]
      rw [show -1 - σ + (1 + σ) = (0 : ℝ) by ring, Real.rpow_zero, mul_one]
      exact hc _ hp
    · rw [norm_zero]; exact hg0 i
  have hfs' : Summable fun i : ℕ => f (i + k) := Summable.of_norm_bounded hgs hfg
  have hfs : Summable f := (summable_nat_add_iff k).mp hfs'
  have hprimes : ∑' p : Nat.Primes, c p / (p : ℂ) ^ (1 + s) = ∑' n : ℕ, f n := by
    rw [← Function.Injective.tsum_eq (g := ((↑) : Nat.Primes → ℕ)) Subtype.val_injective
      (f := f) ?_]
    · apply tsum_congr
      intro p
      simp [hf_def, p.prop]
    · intro n hn
      simp only [Function.mem_support, hf_def, ne_eq, ite_eq_right_iff, not_forall] at hn
      exact ⟨⟨n, hn.1⟩, rfl⟩
  have hsplit := hfs.sum_add_tsum_nat_add k
  have hfin : ∑ p ∈ (Finset.range k).filter Nat.Prime, c p / (p : ℂ) ^ (1 + s) =
      ∑ i ∈ Finset.range k, f i := by
    rw [Finset.sum_filter]
  rw [hprimes, ← hsplit, hfin, add_sub_cancel_left]
  exact (tsum_of_norm_bounded hgs.hasSum hfg).trans (Real.tsum_le_of_sum_range_le hg0 hgpart)

/-- `h_p(z) h_p(w) = p^{-1-a(z+w)} - p^{-1-a(z+1)} - p^{-1-a(1+w)} + p^{-1-2a}`. -/
lemma hcoef_mul_hcoef (a : ℝ) (p : ℕ) (hp : 0 < p) (z w : ℂ) :
    hcoef a p z * hcoef a p w =
      1 / (p : ℂ) ^ (1 + (a : ℂ) * (z + w)) - 1 / (p : ℂ) ^ (1 + (a : ℂ) * (z + 1)) -
        1 / (p : ℂ) ^ (1 + (a : ℂ) * (1 + w)) + 1 / (p : ℂ) ^ (1 + (a : ℂ) * 2) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  set u : ℂ := (p : ℂ) ^ ((a : ℂ) * z) with hu_def
  set v : ℂ := (p : ℂ) ^ ((a : ℂ) * w) with hv_def
  set q : ℂ := (p : ℂ) ^ (a : ℂ) with hq_def
  have hu : u ≠ 0 := natCast_cpow_ne_zero hp.ne' _
  have hv : v ≠ 0 := natCast_cpow_ne_zero hp.ne' _
  have hq : q ≠ 0 := natCast_cpow_ne_zero hp.ne' _
  have e1 : (p : ℂ) ^ (1 + (a : ℂ) * (z + w)) = p * u * v := by
    rw [show 1 + (a : ℂ) * (z + w) = 1 + ((a : ℂ) * z + (a : ℂ) * w) by ring,
      Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_one]; ring
  have e2 : (p : ℂ) ^ (1 + (a : ℂ) * (z + 1)) = p * u * q := by
    rw [show 1 + (a : ℂ) * (z + 1) = 1 + ((a : ℂ) * z + (a : ℂ)) by ring,
      Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_one]; ring
  have e3 : (p : ℂ) ^ (1 + (a : ℂ) * (1 + w)) = p * q * v := by
    rw [show 1 + (a : ℂ) * (1 + w) = 1 + ((a : ℂ) + (a : ℂ) * w) by ring,
      Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_one]; ring
  have e4 : (p : ℂ) ^ (1 + (a : ℂ) * 2) = p * q * q := by
    rw [show 1 + (a : ℂ) * 2 = 1 + ((a : ℂ) + (a : ℂ)) by ring,
      Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_one]; ring
  have hs : ((Real.sqrt p : ℂ))⁻¹ * ((Real.sqrt p : ℂ))⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have hcz : hcoef a p z = ((Real.sqrt p : ℂ))⁻¹ * (u⁻¹ - q⁻¹) := by
    rw [hcoef, Complex.cpow_neg, Complex.cpow_neg]
  have hcw : hcoef a p w = ((Real.sqrt p : ℂ))⁻¹ * (v⁻¹ - q⁻¹) := by
    rw [hcoef, Complex.cpow_neg, Complex.cpow_neg]
  rw [hcz, hcw, e1, e2, e3, e4]
  calc ((Real.sqrt p : ℂ))⁻¹ * (u⁻¹ - q⁻¹) * (((Real.sqrt p : ℂ))⁻¹ * (v⁻¹ - q⁻¹))
      = (((Real.sqrt p : ℂ))⁻¹ * ((Real.sqrt p : ℂ))⁻¹) * ((u⁻¹ - q⁻¹) * (v⁻¹ - q⁻¹)) := by ring
    _ = _ := by rw [hs]; field_simp; ring

lemma conj_natCast_cpow (p : ℕ) (x : ℂ) :
    (starRingEnd ℂ) ((p : ℂ) ^ x) = (p : ℂ) ^ ((starRingEnd ℂ) x) := by
  have h := Complex.conj_cpow (p : ℂ) ((starRingEnd ℂ) x)
    (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne)
  rw [Complex.conj_natCast, Complex.conj_conj] at h
  exact h.symm

lemma conj_hcoef (a : ℝ) (p : ℕ) (z : ℂ) :
    (starRingEnd ℂ) (hcoef a p z) = hcoef a p ((starRingEnd ℂ) z) := by
  simp only [hcoef, map_mul, map_sub, map_inv₀, Complex.conj_ofReal, conj_natCast_cpow, map_neg]

/-- `log(1/(aζ)) = -log a - log ζ` for `a > 0`, `Re ζ > 0`. -/
lemma log_one_div_mul (a : ℝ) (ha : 0 < a) (ζ : ℂ) (hζ : 0 < ζ.re) :
    Complex.log (1 / ((a : ℂ) * ζ)) = -(Real.log a : ℂ) - Complex.log ζ := by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  have harg : ((a : ℂ) * ζ).arg ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    have : ((a : ℂ) * ζ).re = a * ζ.re := by simp
    rw [this] at h
    nlinarith [h.1]
  rw [one_div, Complex.log_inv _ harg, Complex.log_ofReal_mul ha hζ0]
  ring

/-- One of the four prime sums in (5.5): with `s = a ζ`, `Re ζ = 2`, `|ζ| ≤ M`, the truncated
sum minus its logarithmic part tends to the value at `0` of the holomorphic remainder, uniformly
in the parameter. -/
lemma single_lim (c : ℕ → ℂ) (Hc : ℝ) (hc : ∀ p : ℕ, p.Prime → ‖c p‖ ≤ Hc)
    (δL : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (G : ℂ → ℂ)
    (hGd : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r))
    (hGeq : ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < w.re →
      (∑' p : Nat.Primes, c p / (p : ℂ) ^ (1 + w)) - δL w = G w)
    (a : ℝ → ℝ) (Y : ℝ → ℕ) (ha : Tendsto a atTop (𝓝[>] (0 : ℝ)))
    (hY1 : ∀ᶠ X in atTop, 1 ≤ Y X)
    (hY : Tendsto (fun X : ℝ => (Y X : ℝ) ^ (-(2 * a X)) / a X) atTop (𝓝 0))
    (K : Set (ℝ × ℝ)) (ζ : ℝ × ℝ → ℂ) (M : ℝ) (hζ : ∀ ts ∈ K, (ζ ts).re = 2 ∧ ‖ζ ts‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ ts ∈ K,
      ‖(∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
          c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ ts)) - δL ((a X : ℂ) * ζ ts) - G 0‖ < ε := by
  have hHc : 0 ≤ Hc := (norm_nonneg _).trans (hc 2 Nat.prime_two)
  have hGc : ContinuousAt G 0 :=
    (hGd.differentiableAt (Metric.ball_mem_nhds 0 hr)).continuousAt
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.mp hGc (ε / 2) (by linarith)
  obtain ⟨ha, ha0⟩ := tendsto_nhdsWithin_iff.mp ha
  have hm : 0 < min δ r / (|M| + 1) := by
    have := lt_min hδ hr
    positivity
  have hasmall : ∀ᶠ X in atTop, a X < min δ r / (|M| + 1) := ha.eventually (gt_mem_nhds hm)
  have htail : ∀ᶠ X in atTop, (Y X : ℝ) ^ (-(2 * a X)) / a X < ε / (Hc + 1) :=
    hY.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ha0, hasmall, htail, hY1] with X hX0 hXs hXt hXY
  have hX0' : (0 : ℝ) < a X := hX0
  intro ts hts
  obtain ⟨hre, hM⟩ := hζ ts hts
  set s : ℂ := (a X : ℂ) * ζ ts with hs_def
  have hsre : s.re = a X * 2 := by simp [hs_def, hre]
  have hsre0 : 0 < s.re := by rw [hsre]; positivity
  have hsnorm : ‖s‖ < min δ r := by
    rw [hs_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0'.le]
    have h1 : ‖ζ ts‖ ≤ |M| + 1 := by linarith [le_abs_self M]
    calc a X * ‖ζ ts‖ ≤ a X * (|M| + 1) := mul_le_mul_of_nonneg_left h1 hX0'.le
      _ < min δ r / (|M| + 1) * (|M| + 1) := by
          apply mul_lt_mul_of_pos_right hXs; positivity
      _ = min δ r := by field_simp
  have hsball : s ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hsnorm.trans_le (min_le_right _ _)
  have hG := hGeq s hsball hsre0
  have hGs : ‖G s - G 0‖ < ε / 2 := by
    have := hδG (show dist s 0 < δ by
      rw [dist_zero_right]; exact hsnorm.trans_le (min_le_left _ _))
    rwa [dist_eq_norm] at this
  have htb := tail_bound c Hc hc (Y X) hXY s hsre0
  have htb' : Hc * (Y X : ℝ) ^ (-s.re) / s.re < ε / 2 := by
    rw [hsre, show -(a X * 2) = -(2 * a X) by ring]
    have h2 : Hc * (Y X : ℝ) ^ (-(2 * a X)) / (a X * 2) =
        (Hc / 2) * ((Y X : ℝ) ^ (-(2 * a X)) / a X) := by field_simp
    rw [h2]
    have h3 : 0 ≤ (Y X : ℝ) ^ (-(2 * a X)) / a X := by positivity
    calc Hc / 2 * ((Y X : ℝ) ^ (-(2 * a X)) / a X) ≤ Hc / 2 * (ε / (Hc + 1)) :=
          mul_le_mul_of_nonneg_left hXt.le (by positivity)
      _ < ε / 2 := by
          rw [show Hc / 2 * (ε / (Hc + 1)) = ε / 2 * (Hc / (Hc + 1)) by ring]
          have : Hc / (Hc + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          nlinarith
  have hdecomp : (∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
        c p / (p : ℂ) ^ (1 + s)) - δL s - G 0 =
      -((∑' p : Nat.Primes, c p / (p : ℂ) ^ (1 + s)) -
        ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + s)) +
        (G s - G 0) := by
    rw [← hG]; ring
  rw [hdecomp]
  calc _ ≤ ‖-((∑' p : Nat.Primes, c p / (p : ℂ) ^ (1 + s)) -
        ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + s))‖ +
        ‖G s - G 0‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by rw [norm_neg]; linarith
    _ = ε := by ring

/-- The four prime sums of (5.5) together: if the truncated sums `F X` are the signed sum of the
four truncated prime sums at `a ζ_k`, and the limit `f` is the same signed sum of the logarithmic
parts (for every `a > 0`), then `F X → f` uniformly on `K`. -/
lemma four_lim (c : ℕ → ℂ) (Hc : ℝ) (hc : ∀ p : ℕ, p.Prime → ‖c p‖ ≤ Hc) (δL : ℂ → ℂ)
    (horth : HolEquivAtZero (fun w : ℂ => ∑' p : Nat.Primes, c p / (p : ℂ) ^ (1 + w)) δL)
    (a : ℝ → ℝ) (Y : ℝ → ℕ) (ha : Tendsto a atTop (𝓝[>] (0 : ℝ)))
    (hY1 : ∀ᶠ X in atTop, 1 ≤ Y X)
    (hY : Tendsto (fun X : ℝ => (Y X : ℝ) ^ (-(2 * a X)) / a X) atTop (𝓝 0))
    (K : Set (ℝ × ℝ)) (ζ₁ ζ₂ ζ₃ ζ₄ : ℝ × ℝ → ℂ) (M : ℝ)
    (h₁ : ∀ ts ∈ K, (ζ₁ ts).re = 2 ∧ ‖ζ₁ ts‖ ≤ M) (h₂ : ∀ ts ∈ K, (ζ₂ ts).re = 2 ∧ ‖ζ₂ ts‖ ≤ M)
    (h₃ : ∀ ts ∈ K, (ζ₃ ts).re = 2 ∧ ‖ζ₃ ts‖ ≤ M) (h₄ : ∀ ts ∈ K, (ζ₄ ts).re = 2 ∧ ‖ζ₄ ts‖ ≤ M)
    (F : ℝ → ℝ × ℝ → ℂ) (f : ℝ × ℝ → ℂ)
    (hF : ∀ (X : ℝ), ∀ ts ∈ K, F X ts =
      (∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₁ ts)) -
      (∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₂ ts)) -
      (∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₃ ts)) +
      (∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime, c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₄ ts)))
    (hf : ∀ (b : ℝ), 0 < b → ∀ ts ∈ K, f ts =
      δL ((b : ℂ) * ζ₁ ts) - δL ((b : ℂ) * ζ₂ ts) - δL ((b : ℂ) * ζ₃ ts) + δL ((b : ℂ) * ζ₄ ts)) :
    TendstoUniformlyOn F f atTop K := by
  obtain ⟨r, hr, G, hGd, hGeq⟩ := horth
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have e1 := single_lim c Hc hc δL r hr G hGd hGeq a Y ha hY1 hY K ζ₁ M h₁ (ε / 4) (by positivity)
  have e2 := single_lim c Hc hc δL r hr G hGd hGeq a Y ha hY1 hY K ζ₂ M h₂ (ε / 4) (by positivity)
  have e3 := single_lim c Hc hc δL r hr G hGd hGeq a Y ha hY1 hY K ζ₃ M h₃ (ε / 4) (by positivity)
  have e4 := single_lim c Hc hc δL r hr G hGd hGeq a Y ha hY1 hY K ζ₄ M h₄ (ε / 4) (by positivity)
  obtain ⟨-, ha0⟩ := tendsto_nhdsWithin_iff.mp ha
  filter_upwards [e1, e2, e3, e4, ha0] with X g1 g2 g3 g4 hX0
  intro ts hts
  have hX0' : (0 : ℝ) < a X := hX0
  rw [dist_eq_norm, hF X ts hts, hf (a X) hX0' ts hts]
  set S₁ : ℂ := ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
    c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₁ ts)
  set S₂ : ℂ := ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
    c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₂ ts)
  set S₃ : ℂ := ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
    c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₃ ts)
  set S₄ : ℂ := ∑ p ∈ (Finset.range (Y X + 1)).filter Nat.Prime,
    c p / (p : ℂ) ^ (1 + (a X : ℂ) * ζ₄ ts)
  set T₁ : ℂ := S₁ - δL ((a X : ℂ) * ζ₁ ts) - G 0
  set T₂ : ℂ := S₂ - δL ((a X : ℂ) * ζ₂ ts) - G 0
  set T₃ : ℂ := S₃ - δL ((a X : ℂ) * ζ₃ ts) - G 0
  set T₄ : ℂ := S₄ - δL ((a X : ℂ) * ζ₄ ts) - G 0
  have hT : δL ((a X : ℂ) * ζ₁ ts) - δL ((a X : ℂ) * ζ₂ ts) - δL ((a X : ℂ) * ζ₃ ts) +
      δL ((a X : ℂ) * ζ₄ ts) - (S₁ - S₂ - S₃ + S₄) = -T₁ + T₂ + T₃ - T₄ := by
    simp only [T₁, T₂, T₃, T₄]; ring
  rw [hT]
  have b1 := g1 ts hts
  have b2 := g2 ts hts
  have b3 := g3 ts hts
  have b4 := g4 ts hts
  calc ‖-T₁ + T₂ + T₃ - T₄‖ ≤ ‖-T₁ + T₂ + T₃‖ + ‖T₄‖ := norm_sub_le _ _
    _ ≤ ‖-T₁ + T₂‖ + ‖T₃‖ + ‖T₄‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖-T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by rw [norm_neg]; linarith
    _ = ε := by ring

lemma norm_one_add_mul_I_le (t R : ℝ) (ht : t ∈ Icc (-R) R) :
    ‖1 + (t : ℂ) * I‖ ≤ 1 + |R| := by
  have h1 : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
  calc ‖1 + (t : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = 1 + |t| := by rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ 1 + |R| := by linarith [le_abs_self R]

end NoiseCov

open NoiseCov

/-- **The arithmetic covariances (5.5).** -/
theorem arithCovariance : ArithCovariance := by
  intro m A hA i j R a Y ha hY1 hY
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R with hK
  set M : ℝ := 2 + 2 * |R| with hM
  have hbd : ∀ (k : Fin m) (p : ℕ), p.Prime → ‖A.b k p 1‖ ≤ A.H :=
    fun k p hp => hA.bound k p 1 hp le_rfl
  have hc1 : ∀ p : ℕ, p.Prime → ‖A.b i p 1 * (starRingEnd ℂ) (A.b j p 1)‖ ≤ (A.H : ℝ) ^ 2 := by
    intro p hp
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hbd i p hp) (hbd j p hp) (norm_nonneg _) (Nat.cast_nonneg _)
  have hc2 : ∀ p : ℕ, p.Prime → ‖A.b i p 1 * A.b j p 1‖ ≤ (A.H : ℝ) ^ 2 := by
    intro p hp
    rw [norm_mul, sq]
    exact mul_le_mul (hbd i p hp) (hbd j p hp) (norm_nonneg _) (Nat.cast_nonneg _)
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hzK : ∀ ts ∈ K, ‖1 + (ts.1 : ℂ) * I‖ ≤ 1 + |R| ∧ ‖1 + (ts.2 : ℂ) * I‖ ≤ 1 + |R| := by
    intro ts hts
    exact ⟨norm_one_add_mul_I_le ts.1 R (mem_prod.mp hts).1,
      norm_one_add_mul_I_le ts.2 R (mem_prod.mp hts).2⟩
  have h₂ : ∀ ts ∈ K, ((1 + (ts.1 : ℂ) * I) + 1).re = 2 ∧ ‖(1 + (ts.1 : ℂ) * I) + 1‖ ≤ M := by
    intro ts hts
    refine ⟨by norm_num, ?_⟩
    have := (hzK ts hts).1
    calc _ ≤ ‖1 + (ts.1 : ℂ) * I‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ M := by rw [norm_one, hM]; linarith
  have h₄ : ∀ ts ∈ K, ((fun _ : ℝ × ℝ => (2 : ℂ)) ts).re = 2 ∧
      ‖(fun _ : ℝ × ℝ => (2 : ℂ)) ts‖ ≤ M := by
    intro ts _
    refine ⟨by norm_num, ?_⟩
    simp only [Complex.norm_two, hM]
    linarith
  constructor
  · refine four_lim (fun p : ℕ => A.b i p 1 * (starRingEnd ℂ) (A.b j p 1)) _ hc1 _ (hA.orth₁ i j)
      a Y ha hY1 hY K
      (fun ts : ℝ × ℝ => (1 + (ts.1 : ℂ) * I) + (starRingEnd ℂ) (1 + (ts.2 : ℂ) * I))
      (fun ts : ℝ × ℝ => (1 + (ts.1 : ℂ) * I) + 1)
      (fun ts : ℝ × ℝ => 1 + (starRingEnd ℂ) (1 + (ts.2 : ℂ) * I))
      (fun _ : ℝ × ℝ => (2 : ℂ)) M ?_ h₂ ?_ h₄ _ _ ?_ ?_
    · intro ts hts
      refine ⟨by norm_num, ?_⟩
      obtain ⟨g1, g2⟩ := hzK ts hts
      calc _ ≤ ‖1 + (ts.1 : ℂ) * I‖ + ‖(starRingEnd ℂ) (1 + (ts.2 : ℂ) * I)‖ := norm_add_le _ _
        _ ≤ M := by rw [Complex.norm_conj, hM]; linarith
    · intro ts hts
      refine ⟨by norm_num, ?_⟩
      have g2 := (hzK ts hts).2
      calc _ ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) (1 + (ts.2 : ℂ) * I)‖ := norm_add_le _ _
        _ ≤ M := by rw [Complex.norm_conj, norm_one, hM]; linarith
    · intro X ts _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : 0 < p := (Finset.mem_filter.mp hp).2.pos
      rw [conj_hcoef, mul_assoc (A.b i p 1 * (starRingEnd ℂ) (A.b j p 1)),
        hcoef_mul_hcoef _ _ hp']
      ring
    · intro b hb ts _
      split_ifs with hij
      · rw [log_one_div_mul b hb _ (by norm_num), log_one_div_mul b hb _ (by norm_num),
          log_one_div_mul b hb _ (by norm_num), log_one_div_mul b hb _ (by norm_num), logCov]
        ring
      · ring
  · refine four_lim (fun p : ℕ => A.b i p 1 * A.b j p 1) _ hc2 _ (hA.orth₂ i j)
      a Y ha hY1 hY K (fun ts : ℝ × ℝ => (1 + (ts.1 : ℂ) * I) + (1 + (ts.2 : ℂ) * I))
      (fun ts : ℝ × ℝ => (1 + (ts.1 : ℂ) * I) + 1) (fun ts : ℝ × ℝ => 1 + (1 + (ts.2 : ℂ) * I))
      (fun _ : ℝ × ℝ => (2 : ℂ)) M ?_ h₂ ?_ h₄ _ _ ?_ ?_
    · intro ts hts
      refine ⟨by norm_num, ?_⟩
      obtain ⟨g1, g2⟩ := hzK ts hts
      calc _ ≤ ‖1 + (ts.1 : ℂ) * I‖ + ‖1 + (ts.2 : ℂ) * I‖ := norm_add_le _ _
        _ ≤ M := by rw [hM]; linarith
    · intro ts hts
      refine ⟨by norm_num, ?_⟩
      have g2 := (hzK ts hts).2
      calc _ ≤ ‖(1 : ℂ)‖ + ‖1 + (ts.2 : ℂ) * I‖ := norm_add_le _ _
        _ ≤ M := by rw [norm_one, hM]; linarith
    · intro X ts _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : 0 < p := (Finset.mem_filter.mp hp).2.pos
      rw [mul_assoc (A.b i p 1 * A.b j p 1), hcoef_mul_hcoef _ _ hp']
      ring
    · intro b hb ts _
      split_ifs with hij
      · rw [log_one_div_mul b hb _ (by norm_num), log_one_div_mul b hb _ (by norm_num),
          log_one_div_mul b hb _ (by norm_num), log_one_div_mul b hb _ (by norm_num), logCov]
        ring
      · ring

/-! ## The derivative and its second moment -/

namespace NoiseCov

lemma hasDerivAt_hcoef (a : ℝ) (p : ℕ) (t : ℝ) (hp : 0 < p) :
    HasDerivAt (fun s : ℝ => hcoef a p (1 + (s : ℂ) * I)) (hcoefDeriv a p t) t := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h1 : HasDerivAt (fun u : ℂ => -((a : ℂ) * (1 + u * I))) (-((a : ℂ) * (1 * I))) (t : ℂ) :=
    ((((hasDerivAt_id' (t : ℂ)).mul_const I).const_add 1).const_mul (a : ℂ)).neg
  have h2 := h1.const_cpow (c := (p : ℂ)) (Or.inl hp0)
  have h3 := (h2.sub_const ((p : ℂ) ^ (-(a : ℂ)))).const_mul (((Real.sqrt p : ℂ))⁻¹)
  have h4 := h3.comp_ofReal
  unfold hcoef
  convert h4 using 1
  rw [hcoefDeriv, Complex.natCast_log]
  ring

lemma prime_eq_of_isSquare_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : IsSquare (p * q)) :
    p = q := by
  obtain ⟨k, hk⟩ := h
  have hpk : p ∣ k := by
    have : p ∣ k * k := hk ▸ dvd_mul_right p q
    rcases hp.dvd_mul.mp this with h | h <;> exact h
  obtain ⟨l, rfl⟩ := hpk
  have hq' : q = l * (p * l) := by
    have h2 : p * q = p * (l * (p * l)) := by rw [hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos h2
  have hpq : p ∣ q := ⟨l * l, by rw [hq']; ring⟩
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq

lemma sum_filter_prime_eq {β : Type*} [AddCommMonoid β] (V : ℕ) (g : ℕ → β) :
    ∑ p ∈ (Finset.range (V + 1)).filter Nat.Prime, g p =
      ∑ n ∈ Finset.Icc 1 V, (if n.Prime then g n else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩

lemma norm_hcoefDeriv (a : ℝ) (ha : 0 ≤ a) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖hcoefDeriv a p t‖ =
      (Real.sqrt p)⁻¹ * ((a * Real.log p) * Real.exp (-(a * Real.log p))) := by
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [hcoefDeriv, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg, norm_mul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hlog, Complex.norm_natCast_cpow_of_pos hp]
  have hre : (-((a : ℂ) * (1 + (t : ℂ) * I))).re = -a := by simp
  rw [hre, Real.rpow_def_of_pos (by exact_mod_cast hp)]
  ring_nf

lemma mul_exp_neg_le_one (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos y)]
  linarith [Real.add_one_le_exp y]

/-- `|∂_t h_p|² ≤ a log p p^{-1-a}` (using `y e^{-y} ≤ 1` with `y = a log p`). -/
lemma norm_hcoefDeriv_sq_le (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖hcoefDeriv a p t‖ ^ 2 ≤ a * (Real.log p * (Real.exp (-(a * Real.log p)) / p)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [norm_hcoefDeriv a ha.le p hp t]
  set y : ℝ := a * Real.log p with hy
  have hy0 : 0 ≤ y := mul_nonneg ha.le hlog
  have hs : ((Real.sqrt p)⁻¹) ^ 2 = 1 / p := by
    rw [inv_pow, Real.sq_sqrt hp'.le, one_div]
  have h1 := mul_exp_neg_le_one y
  have he : 0 < Real.exp (-y) := Real.exp_pos _
  calc ((Real.sqrt p)⁻¹ * (y * Real.exp (-y))) ^ 2
      = (1 / p) * (y * Real.exp (-y)) * (y * Real.exp (-y)) := by rw [mul_pow, hs]; ring
    _ ≤ (1 / p) * (y * Real.exp (-y)) * 1 := by
        apply mul_le_mul_of_nonneg_left h1; positivity
    _ = a * (Real.log p * (Real.exp (-y) / p)) := by rw [hy]; ring

/-- `|∂_t h_p| p ≤ 2p` for `0 ≤ a ≤ 1` (using `log p ≤ 2 √p`). -/
lemma norm_hcoefDeriv_mul_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (p : ℕ) (hp : 0 < p) (t : ℝ) :
    ‖hcoefDeriv a p t‖ * p ≤ 2 * p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [norm_hcoefDeriv a ha0 p hp t]
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp'.le
  have h1 : (a * Real.log p) * Real.exp (-(a * Real.log p)) ≤ Real.log p := by
    have he : Real.exp (-(a * Real.log p)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg ha0 hlog; linarith)
    have h2 : a * Real.log p ≤ Real.log p := by nlinarith
    calc (a * Real.log p) * Real.exp (-(a * Real.log p)) ≤ (a * Real.log p) * 1 :=
          mul_le_mul_of_nonneg_left he (mul_nonneg ha0 hlog)
      _ ≤ Real.log p := by linarith
  have h2 : Real.log p ≤ 2 * Real.sqrt p := by
    have h3 : Real.log p = 2 * Real.log (Real.sqrt p) := by
      rw [Real.log_sqrt hp'.le]; ring
    have h4 := Real.log_le_sub_one_of_pos hsq
    linarith
  calc (Real.sqrt p)⁻¹ * ((a * Real.log p) * Real.exp (-(a * Real.log p))) * p
      ≤ (Real.sqrt p)⁻¹ * Real.log p * p := by
        apply mul_le_mul_of_nonneg_right _ hp'.le
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.log p * Real.sqrt p := by
        have hsq' : Real.sqrt p ≠ 0 := hsq.ne'
        calc (Real.sqrt p)⁻¹ * Real.log p * p
            = (Real.sqrt p)⁻¹ * Real.log p * (Real.sqrt p * Real.sqrt p) := by rw [hss]
          _ = Real.log p * Real.sqrt p := by field_simp
    _ ≤ 2 * Real.sqrt p * Real.sqrt p := by
        exact mul_le_mul_of_nonneg_right h2 hsq.le
    _ = 2 * p := by rw [mul_assoc, hss]

/-- The diagonal of the second moment of a sum over primes. -/
lemma sq_part_prime_le (V : ℕ) (c : ℕ → ℂ) (hc : ∀ n : ℕ, ¬ n.Prime → c n = 0) :
    ∑ m ∈ Finset.Icc 1 V, ∑ n ∈ (Finset.Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
        ‖c m‖ * ‖c n‖ ≤ ∑ m ∈ Finset.Icc 1 V, ‖c m‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.sum_eq_single m]
  · rw [sq]
  · intro n hn hnm
    simp only [Finset.mem_filter] at hn
    by_cases hmp : m.Prime
    · by_cases hnp : n.Prime
      · exact absurd (prime_eq_of_isSquare_mul hmp hnp hn.2).symm hnm
      · rw [hc n hnp, norm_zero, mul_zero]
    · rw [hc m hmp, norm_zero, zero_mul]
  · intro hm'
    exact absurd (Finset.mem_filter.mpr ⟨hm, ⟨m, rfl⟩⟩) hm'

end NoiseCov

open NoiseCov

/-- **The derivative and its second moment (tightness step of Proposition 5.1).** -/
theorem derivSecondMoment : DerivSecondMoment := by
  refine ⟨fun a p t hp => hasDerivAt_hcoef a p t hp, ?_⟩
  intro m A hA j C₀ R a Y w hw ha hY4
  set H : ℝ := (A.H : ℝ) with hH
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  refine ⟨4 * H ^ 2 + 10 * max C₀ 0 * H ^ 2, ?_⟩
  obtain ⟨ha', ha0⟩ := tendsto_nhdsWithin_iff.mp ha
  have ha1 : ∀ᶠ X in atTop, a X < 1 := ha'.eventually (gt_mem_nhds one_pos)
  filter_upwards [hw, ha0, ha1, hY4, eventually_ge_atTop (1 : ℝ)] with X hwX hX0 hX1 hYX hX
  intro t _
  have hX0' : 0 < a X := hX0
  have hXpos : 0 < X := by linarith
  set V : ℕ := Y X with hV
  set c : ℕ → ℂ := fun n => if n.Prime then A.b j n 1 * hcoefDeriv (a X) n t else 0 with hc_def
  have hc0 : ∀ n : ℕ, ¬ n.Prime → c n = 0 := fun n hn => by simp [hc_def, hn]
  have hsum : ∀ D : ℤ, ∑ p ∈ (Finset.range (V + 1)).filter Nat.Prime,
      A.b j p 1 * hcoefDeriv (a X) p t * (kronecker D p : ℂ) =
        ∑ n ∈ Finset.Icc 1 V, c n * (kronecker D n : ℂ) := by
    intro D
    rw [sum_filter_prime_eq]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hc_def]
    split_ifs <;> simp
  simp_rw [hsum]
  -- bounds on the coefficients
  have hcb : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ H * ‖hcoefDeriv (a X) n t‖ := by
    intro n hn
    simp only [hc_def, hn, ↓reduceIte, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA.bound j n 1 hn le_rfl) (norm_nonneg _)
  -- the diagonal
  have hdiag : ∑ m ∈ Finset.Icc 1 V, ‖c m‖ ^ 2 ≤ 4 * H ^ 2 := by
    have h1 : ∑ m ∈ Finset.Icc 1 V, ‖c m‖ ^ 2 =
        ∑ p ∈ Nat.primesLE V, ‖c p‖ ^ 2 := by
      rw [Nat.primesLE_eq_filter_range, sum_filter_prime_eq]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with hn
      · rfl
      · rw [hc0 n hn, norm_zero]; ring
    rw [h1]
    calc ∑ p ∈ Nat.primesLE V, ‖c p‖ ^ 2
        ≤ ∑ p ∈ Nat.primesLE V,
            H ^ 2 * (a X * (Real.log p * (Real.exp (-(a X * Real.log p)) / p))) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := Nat.prime_of_mem_primesLE hp
          calc ‖c p‖ ^ 2 ≤ (H * ‖hcoefDeriv (a X) p t‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hcb p hpp) 2
            _ = H ^ 2 * ‖hcoefDeriv (a X) p t‖ ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
                (norm_hcoefDeriv_sq_le (a X) hX0' p hpp.pos t) (by positivity)
      _ = H ^ 2 * a X * ∑ p ∈ Nat.primesLE V,
            Real.log p * (Real.exp (-(a X * Real.log p)) / p) := by
          rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      _ ≤ H ^ 2 * a X * (Real.log 4 * (1 + 1 / a X)) :=
          mul_le_mul_of_nonneg_left (sum_log_div_le (a X) hX0' V) (by positivity)
      _ = H ^ 2 * Real.log 4 * (a X + 1) := by field_simp
      _ ≤ H ^ 2 * 2 * 2 := by
          have hl4 := log_four_le_two
          have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have : a X + 1 ≤ 2 := by linarith
          gcongr
      _ = 4 * H ^ 2 := by ring
  -- the off-diagonal
  have hS : ∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n ≤ 2 * H * (V : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n ≤ ∑ n ∈ Finset.Icc 1 V, 2 * H * (V : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnV : (n : ℝ) ≤ V := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          by_cases hnp : n.Prime
          · calc ‖c n‖ * n ≤ H * ‖hcoefDeriv (a X) n t‖ * n :=
                  mul_le_mul_of_nonneg_right (hcb n hnp) (Nat.cast_nonneg _)
              _ = H * (‖hcoefDeriv (a X) n t‖ * n) := by ring
              _ ≤ H * (2 * n) := mul_le_mul_of_nonneg_left
                  (norm_hcoefDeriv_mul_le (a X) hX0'.le hX1.le n hnp.pos t) hH0
              _ ≤ 2 * H * (V : ℝ) := by nlinarith
          · rw [hc0 n hnp, norm_zero, zero_mul]; positivity
      _ = 2 * H * (V : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel]
          ring
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n := Finset.sum_nonneg fun n _ => by positivity
  have hS2 : (∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n) ^ 2 ≤ 4 * H ^ 2 * X ^ (1 / 2 : ℝ) := by
    calc (∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n) ^ 2 ≤ (2 * H * (V : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hS0 hS 2
      _ = 4 * H ^ 2 * (V : ℝ) ^ (4 : ℕ) := by ring
      _ ≤ 4 * H ^ 2 * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hYX (by positivity)
  have hlogX : Real.log X * (X ^ (-(9 / 10 : ℝ)) * X ^ (1 / 2 : ℝ)) ≤ 5 / 2 := by
    rw [← Real.rpow_add hXpos]
    have h1 := Real.log_le_rpow_div hXpos.le (show (0 : ℝ) < 2 / 5 by norm_num)
    have h2 : X ^ (2 / 5 : ℝ) * X ^ (-(9 / 10) + 1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hXpos]; norm_num
    have h3 : 0 ≤ X ^ (-(9 / 10) + 1 / 2 : ℝ) := by positivity
    calc Real.log X * X ^ (-(9 / 10) + 1 / 2 : ℝ)
        ≤ X ^ (2 / 5 : ℝ) / (2 / 5) * X ^ (-(9 / 10) + 1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = 5 / 2 := by rw [div_mul_eq_mul_div, h2]; norm_num
  have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have hoff : max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) *
      (∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n) ^ 2 ≤ 10 * max C₀ 0 * H ^ 2 := by
    calc max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n) ^ 2
        ≤ max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) * (4 * H ^ 2 * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = 4 * max C₀ 0 * H ^ 2 * (Real.log X * (X ^ (-(9 / 10 : ℝ)) * X ^ (1 / 2 : ℝ))) := by
          ring
      _ ≤ 4 * max C₀ 0 * H ^ 2 * (5 / 2) := mul_le_mul_of_nonneg_left hlogX (by positivity)
      _ = 10 * max C₀ 0 * H ^ 2 := by ring
  calc _ ≤ _ := meanSquare_le X (w X) V c
    _ ≤ (∑ m ∈ Finset.Icc 1 V, ∑ n ∈ (Finset.Icc 1 V).filter (fun n : ℕ => IsSquare (m * n)),
          ‖c m‖ * ‖c n‖) +
        max C₀ 0 * Real.log X * X ^ (-(9 / 10 : ℝ)) * (∑ n ∈ Finset.Icc 1 V, ‖c n‖ * n) ^ 2 :=
        add_le_add (sq_part_le X C₀ (w X) hwX V c) (nonsq_part_le X C₀ (w X) hwX hL0 hXpos V c)
    _ ≤ 4 * H ^ 2 + 10 * max C₀ 0 * H ^ 2 :=
        add_le_add ((sq_part_prime_le V c hc0).trans hdiag) hoff

end

end LocalSigns
