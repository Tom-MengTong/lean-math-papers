import LocalSigns.SanityKernels

/-!
# The relations (2.2) for `λ = 1` (§3.3)

In §3.3 the manuscript deduces Theorem 1.2 from Theorem 2.1 with one real index `λ(n) = 1`, so
that `b(p, ℓ) = 1`, and says that the logarithm of `ζ(1+w)` gives (2.2) with `κ = 1`. All three
relations (2.2) then reduce to the single statement `primeSum_holEquiv`:
`∑_p p^{-1-w} ≃ log(1/w)`.

Proof. For `Re w > 0`, `∑_p -log(1 - p^{-1-w}) = ∑_p p^{-1-w} + R(w)`, where
`R(w) = ∑_p (-log(1 - p^{-1-w}) - p^{-1-w})` converges uniformly on `|w| < 1/4` (each term is
`O(p^{-3/2})`), hence is holomorphic there. The exponential of the left side is `ζ(1+w)`
(Euler product, `riemannZeta_eulerProduct_exp_log`), and `ζ(1+w) = w⁻¹ G(w)` with
`G(w) = riemannZeta₁ (1 + w)` entire and `G(0) = 1`. On a disc where `|G - 1| < 1` the difference
`∑_p -log(1 - p^{-1-w}) - log(1/w) - log G(w)` is continuous on the convex set
`{|w| < r, Re w > 0}` with values in `2πiℤ`, hence constant, and it is `0` on the positive real
axis, where every term is real. So `∑_p p^{-1-w} - log(1/w) = log G(w) - R(w)` there.

Results: `primeSum_holEquiv`, `arithHyp : ArithData.Hyp A1`, and
`hyp : ArithData.Hyp A1 ∧ KernelData.Hyp A1 W1` (with `kernelHyp` from `SanityKernels.lean`).
-/

namespace LocalSigns.SharpSmooth

open LocalSigns Complex Filter Topology Set

noncomputable section

/-! ### Auxiliary definitions and estimates (namespace `ZetaOrth`) -/

namespace ZetaOrth

/-- `p^{-(1+w)}`. -/
def term (p : Nat.Primes) (w : ℂ) : ℂ := (p : ℂ) ^ (-(1 + w))

lemma one_div_cpow_eq (p : Nat.Primes) (w : ℂ) : 1 / (p : ℂ) ^ (1 + w) = term p w := by
  rw [term, cpow_neg, one_div]

lemma norm_term (p : Nat.Primes) (w : ℂ) : ‖term p w‖ = (p : ℝ) ^ (-(1 + w.re)) := by
  rw [term, norm_natCast_cpow_of_pos p.prop.pos]
  simp

lemma two_le_prime (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℝ) := by
  exact_mod_cast p.prop.two_le

lemma one_le_prime (p : Nat.Primes) : (1 : ℝ) ≤ (p : ℝ) := by
  linarith [two_le_prime p]

lemma norm_term_le_of_le (p : Nat.Primes) {w : ℂ} {δ : ℝ} (hw : δ ≤ w.re) :
    ‖term p w‖ ≤ (p : ℝ) ^ (-(1 + δ)) := by
  rw [norm_term]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_prime p) (by linarith)

lemma summable_term {w : ℂ} (hw : 0 < w.re) : Summable fun p : Nat.Primes => term p w := by
  refine Summable.of_norm ?_
  simp_rw [norm_term]
  exact Nat.Primes.summable_rpow.2 (by linarith)

lemma differentiableOn_sumTerm {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' p : Nat.Primes, term p w) {w : ℂ | δ < w.re} := by
  refine differentiableOn_tsum_of_summable_norm (u := fun p : Nat.Primes => (p : ℝ) ^ (-(1 + δ)))
    (Nat.Primes.summable_rpow.2 (by linarith)) (fun p => ?_)
    (isOpen_lt continuous_const Complex.continuous_re) (fun p w hw => norm_term_le_of_le p hw.out.le)
  intro w _
  refine DifferentiableAt.differentiableWithinAt ?_
  exact ((differentiableAt_id.const_add 1).neg).const_cpow
    (Or.inl (Nat.cast_ne_zero.2 p.prop.ne_zero))

lemma continuousOn_sumTerm :
    ContinuousOn (fun w : ℂ => ∑' p : Nat.Primes, term p w) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw' : (0 : ℝ) < w.re := hw
  have hδ : (0 : ℝ) < w.re / 2 := by linarith
  refine ContinuousAt.continuousWithinAt ?_
  refine ((differentiableOn_sumTerm hδ).differentiableAt ?_).continuousAt
  exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show w.re / 2 < w.re; linarith)

/-- `c = 2^{-3/4}`, a bound for `|p^{-(1+w)}|` when `Re w ≥ -1/4`. -/
def cst : ℝ := (2 : ℝ) ^ (-(3 / 4) : ℝ)

lemma cst_lt_one : cst < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma cst_pos : 0 < cst := Real.rpow_pos_of_pos (by norm_num) _

lemma norm_term_le_cst (p : Nat.Primes) {w : ℂ} (hw : -(1 / 4) ≤ w.re) : ‖term p w‖ ≤ cst := by
  refine (norm_term_le_of_le p hw).trans ?_
  rw [cst, show -(1 + -(1 / 4) : ℝ) = -(3 / 4) by norm_num]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_prime p) (by norm_num)

/-- The terms of `∑_p ∑_{k ≥ 2} p^{-k(1+w)}/k`. -/
def rterm (p : Nat.Primes) (w : ℂ) : ℂ := -log (1 - term p w) - term p w

lemma one_sub_term_mem (p : Nat.Primes) {w : ℂ} (hw : -(1 / 4) ≤ w.re) :
    1 - term p w ∈ slitPlane := by
  rw [sub_eq_add_neg]
  exact mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact (norm_term_le_cst p hw).trans_lt cst_lt_one)

lemma norm_rterm_le (p : Nat.Primes) {w : ℂ} (hw : -(1 / 4) ≤ w.re) :
    ‖rterm p w‖ ≤ (1 - cst)⁻¹ / 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  set z := term p w with hz
  have hzc : ‖-z‖ ≤ cst := by rw [norm_neg]; exact norm_term_le_cst p hw
  have hz1 : ‖-z‖ < 1 := hzc.trans_lt cst_lt_one
  have h := norm_log_one_add_sub_self_le hz1
  have heq : rterm p w = -(log (1 + -z) - -z) := by
    rw [rterm, ← hz, ← sub_eq_add_neg]; ring
  rw [heq, norm_neg]
  refine h.trans ?_
  have hz34 : ‖-z‖ ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := by
    rw [norm_neg]
    refine (norm_term_le_of_le p hw).trans (le_of_eq ?_)
    norm_num
  have hsq : ‖-z‖ ^ 2 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    have h0 : (p : ℝ) ^ (-(3 / 2) : ℝ) = (p : ℝ) ^ (-(3 / 4) : ℝ) * (p : ℝ) ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_add (by linarith [two_le_prime p])]; norm_num
    rw [h0, sq]
    exact mul_le_mul hz34 hz34 (norm_nonneg _) (by positivity)
  have hinv : (1 - ‖-z‖)⁻¹ ≤ (1 - cst)⁻¹ :=
    inv_anti₀ (by linarith [cst_lt_one]) (by linarith)
  have hinv0 : 0 ≤ (1 - ‖-z‖)⁻¹ := inv_nonneg.2 (by linarith)
  calc ‖-z‖ ^ 2 * (1 - ‖-z‖)⁻¹ / 2 ≤ (p : ℝ) ^ (-(3 / 2) : ℝ) * (1 - cst)⁻¹ / 2 := by
        gcongr
    _ = (1 - cst)⁻¹ / 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by ring

lemma summable_bound :
    Summable fun p : Nat.Primes => (1 - cst)⁻¹ / 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) :=
  (Nat.Primes.summable_rpow.2 (by norm_num)).mul_left _

lemma summable_rterm {w : ℂ} (hw : -(1 / 4) ≤ w.re) : Summable fun p : Nat.Primes => rterm p w :=
  Summable.of_norm_bounded summable_bound fun p => norm_rterm_le p hw

lemma re_ge_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) : -(1 / 4) ≤ w.re := by
  have h1 : ‖w‖ < 1 / 4 := by simpa using hw
  have h2 := Complex.abs_re_le_norm w
  linarith [(abs_le.1 h2).1]

lemma differentiableOn_sumRterm :
    DifferentiableOn ℂ (fun w : ℂ => ∑' p : Nat.Primes, rterm p w) (Metric.ball (0 : ℂ) (1 / 4)) := by
  refine differentiableOn_tsum_of_summable_norm summable_bound (fun p => ?_) Metric.isOpen_ball
    (fun p w hw => norm_rterm_le p (re_ge_of_mem_ball hw))
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have ht : DifferentiableAt ℂ (fun w : ℂ => term p w) w :=
    ((differentiableAt_id.const_add 1).neg).const_cpow (Or.inl (Nat.cast_ne_zero.2 p.prop.ne_zero))
  exact ((((differentiableAt_const 1).sub ht).clog (one_sub_term_mem p (re_ge_of_mem_ball hw))).neg).sub ht

/-- `w ζ(1+w)`, continued to `w = 0` by `1`. -/
def zeta1 (w : ℂ) : ℂ := riemannZeta₁ (1 + w)

lemma zeta1_zero : zeta1 0 = 1 := by simp [zeta1]

lemma differentiable_zeta1 : Differentiable ℂ zeta1 :=
  differentiable_riemannZeta₁.comp (differentiable_id.const_add 1)

lemma riemannZeta_one_add {w : ℂ} (hw : w ≠ 0) : riemannZeta (1 + w) = w⁻¹ * zeta1 w := by
  rw [riemannZeta_eq_inv_sub_mul (by simpa using hw), zeta1, add_sub_cancel_left]

/-- `log ζ(1+w)` from the Euler product. -/
def logZeta (w : ℂ) : ℂ := ∑' p : Nat.Primes, -log (1 - term p w)

lemma exp_logZeta {w : ℂ} (hw : 0 < w.re) : exp (logZeta w) = riemannZeta (1 + w) :=
  riemannZeta_eulerProduct_exp_log (s := 1 + w) (by simp; linarith)

lemma logZeta_eq {w : ℂ} (hw : 0 < w.re) :
    logZeta w = (∑' p : Nat.Primes, term p w) + ∑' p : Nat.Primes, rterm p w := by
  rw [← (summable_term hw).tsum_add (summable_rterm (by linarith))]
  refine tsum_congr fun p => ?_
  rw [rterm]; ring

/-- At a real point the Euler-product logarithm is real. -/
lemma logZeta_ofReal {a : ℝ} (ha : 0 < a) :
    logZeta (a : ℂ) = ((∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-(1 + a))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, logZeta]
  refine tsum_congr fun p => ?_
  have hb : (p : ℝ) ^ (-(1 + a)) ≤ cst := by
    have := norm_term_le_cst p (w := (a : ℂ)) (by simp; linarith)
    rwa [norm_term, Complex.ofReal_re] at this
  have hb1 : (0 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 + a)) := by linarith [cst_lt_one]
  rw [term, Complex.ofReal_neg, Complex.ofReal_log hb1, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

lemma one_div_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : 1 / w ∈ slitPlane := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  rw [one_div, inv_re]
  exact div_pos hw (normSq_pos.2 hw0)

end ZetaOrth

open ZetaOrth

/-- **The relation (2.2) for `λ = 1`.** `∑_p p^{-1-w} ≃ log(1/w)`: on `Re w > 0` near `0`, the
prime sum minus `log(1/w)` agrees with a function holomorphic on a disc around `0`, namely
`log(w ζ(1+w)) - ∑_p ∑_{k ≥ 2} p^{-k(1+w)}/k`. -/
theorem primeSum_holEquiv :
    HolEquivAtZero (fun w : ℂ => ∑' p : Nat.Primes, 1 / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => Complex.log (1 / w)) := by
  -- the radius: `w ζ(1+w)` stays in the disc `|z - 1| < 1`, and `Re w > -1/4`
  obtain ⟨δ, hδ, hδG⟩ :=
    Metric.continuousAt_iff.1 differentiable_zeta1.continuous.continuousAt 1 one_pos
  set r : ℝ := min δ (1 / 4)
  have hr0 : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (1 / 4) := Metric.ball_subset_ball hr4
  have hGmem : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) r → zeta1 w ∈ slitPlane := by
    intro w hw
    have h1 : dist (zeta1 w) (zeta1 0) < 1 := hδG (lt_of_lt_of_le hw hrδ)
    rw [zeta1_zero, dist_eq_norm] at h1
    have := mem_slitPlane_of_norm_lt_one h1
    rwa [add_sub_cancel] at this
  have hGdiff : DifferentiableOn ℂ (fun w : ℂ => log (zeta1 w)) (Metric.ball 0 r) := fun w hw =>
    ((differentiable_zeta1 w).clog (hGmem w hw)).differentiableWithinAt
  have hRdiff := differentiableOn_sumRterm.mono hball
  -- the branch: `logZeta w - log(1/w) - log(w ζ(1+w))` lies in `2πiℤ` and is continuous on the
  -- connected set `U`, hence constant; it vanishes on the positive axis
  set U : Set ℂ := Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.re}
  set D : ℂ → ℂ := fun w => logZeta w - log (1 / w) - log (zeta1 w) with hD
  have hDcont : ContinuousOn D U := by
    have hL : ContinuousOn logZeta U := by
      refine ((continuousOn_sumTerm.mono inter_subset_right).add
        (hRdiff.continuousOn.mono inter_subset_left)).congr fun w hw => ?_
      exact logZeta_eq hw.2
    refine (hL.sub ?_).sub (hGdiff.continuousOn.mono inter_subset_left)
    intro w hw
    exact ((continuousAt_const.div continuousAt_id (ne_zero_of_re_pos hw.2)).clog
      (one_div_mem_slitPlane hw.2)).continuousWithinAt
  have hDmaps : MapsTo D U (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ) := by
    intro w hw
    have hw0 : w ≠ 0 := ne_zero_of_re_pos hw.2
    have hG0 : zeta1 w ≠ 0 := slitPlane_ne_zero (hGmem w hw.1)
    have hexp : exp (D w) = 1 := by
      simp only [hD, exp_sub, exp_logZeta hw.2, riemannZeta_one_add hw0, exp_log hG0,
        exp_log (one_div_ne_zero hw0)]
      field_simp
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hexp
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn, zsmul_eq_mul]⟩
  have hpre : IsPreconnected U :=
    ((convex_ball 0 r).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ) :=
    isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _)
  -- the base point `a = r/2`
  set a : ℝ := r / 2 with ha_def
  have ha : 0 < a := by positivity
  have haU : (a : ℂ) ∈ U := by
    refine ⟨?_, by simpa using ha⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    linarith [ha_def]
  have hDa : D a = 0 := by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hDmaps haU)
    set ℓ : ℝ := ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-(1 + a)))
    have hL : logZeta a = (ℓ : ℂ) := logZeta_ofReal ha
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have hz : zeta1 a = ((a * Real.exp ℓ : ℝ) : ℂ) := by
      have h := riemannZeta_one_add ha0
      rw [← exp_logZeta (by simpa using ha), hL] at h
      rw [Complex.ofReal_mul, Complex.ofReal_exp, h]
      field_simp
    have hinv : 1 / (a : ℂ) = ((1 / a : ℝ) : ℂ) := by push_cast; rfl
    have him : (D a).im = 0 := by
      simp only [hD, sub_im, hL, Complex.ofReal_im, log_im, hinv, hz,
        Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ 1 / a by positivity),
        Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ a * Real.exp ℓ by positivity), sub_zero]
    rw [← hn, zsmul_eq_mul] at him ⊢
    have h2 : (n : ℝ) * (2 * Real.pi) = 0 := by simpa using him
    have hn0 : n = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact_mod_cast h
      · linarith [Real.pi_pos]
    simp [hn0]
  refine ⟨r, hr0, fun w : ℂ => log (zeta1 w) - ∑' p : Nat.Primes, rterm p w, hGdiff.sub hRdiff, ?_⟩
  intro w hw hre
  have h1 : D w = 0 := (hpre.constant_of_mapsTo hdisc hDcont hDmaps ⟨hw, hre⟩ haU).trans hDa
  have h2 := logZeta_eq hre
  simp only [hD] at h1
  simp only [one_div_cpow_eq]
  linear_combination h1 - h2

/-- **The arithmetic hypotheses (2.1)–(2.2) of Theorem 2.1 hold for `λ = 1`** (§3.3, `κ = 1`). -/
theorem arithHyp : ArithData.Hyp A1 where
  one := fun _ => rfl
  mult := fun j a n _ => by simp [A1]
  real := fun j _ n => by simp [A1]
  bound := fun j p ℓ _ _ => by simp [A1]
  log_factor := fun j p ℓ _ _ => by simp [A1]
  orth₁ := fun i j => by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simpa [A1] using primeSum_holEquiv
  orth₂ := fun i j => by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simpa [A1] using primeSum_holEquiv
  orth₃ := fun j => by
    simpa [A1] using primeSum_holEquiv

/-- **All hypotheses of Theorem 2.1 hold for the data of §3.3.** -/
theorem hyp : ArithData.Hyp A1 ∧ KernelData.Hyp A1 W1 := ⟨arithHyp, kernelHyp⟩

end

end LocalSigns.SharpSmooth
