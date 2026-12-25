import LocalSigns.ZetaOrth

/-!
# Prime sums of Dirichlet characters (round 5d, `DirichletPrimeSum`)

`dirichletPrimeSum`: for a Dirichlet character `χ` mod `N ≥ 1`,
`∑_p χ(p) p^{-1-w} ≃ 1_{χ = 1} log(1/w)` in the sense of `HolEquivAtZero`. The statement is word
for word the body of `DirichletPrimeSum` in `Interfaces5d.lean`.

* **Principal `χ`** (`primeSum_principal`). `χ(p) = 1` for `p ∤ N` and `χ(p) = 0` for `p ∣ N`, so
  the sum is `∑_p p^{-1-w}` minus the finite sum `∑_{p ∣ N} p^{-1-w}`, an entire function. The
  first sum is `primeSum_holEquiv` (`ZetaOrth.lean`).
* **Nonprincipal `χ`** (`primeSum_nonprincipal`). Write `L(w) = L(1+w, χ)`, entire
  (`DirichletCharacter.differentiable_LFunction`) with `c = L(0) ≠ 0`
  (`DirichletCharacter.LFunction_apply_one_ne_zero`). On a disc `|w| < r` with `|L(w) - c| < |c|`
  and `r ≤ 1/4`, `log(L(w)/c)` is holomorphic. For `Re w > 0`,
  `∑_p -log(1 - χ(p)p^{-1-w}) = ∑_p χ(p)p^{-1-w} + R(w)`, with `R` holomorphic on `|w| < 1/4`
  (each term is `O(p^{-3/2})`), and its exponential is `L(w)` (Euler product,
  `DirichletCharacter.LSeries_eulerProduct_exp_log`). So
  `D(w) = ∑_p -log(1 - χ(p)p^{-1-w}) - log(L(w)/c) - log c` is continuous on the convex set
  `{|w| < r, Re w > 0}` with values in `2πiℤ`, hence equal to a constant `D(a)`. Then
  `∑_p χ(p)p^{-1-w} = D(a) + log(L(w)/c) + log c - R(w)` there. The constant need not be
  computed.

The estimates reuse `term`, `cst` and their bounds from `ZetaOrth.lean`; the proofs follow
`primeSum_holEquiv`. Every bound variable has an explicit type.
-/

set_option autoImplicit false

namespace LocalSigns

open Complex Filter Topology Set
open LocalSigns.SharpSmooth.ZetaOrth

noncomputable section

namespace DirichletPrimes

/-! ### The terms `χ(p) p^{-(1+w)}` -/

/-- `χ(p) p^{-(1+w)}`. -/
def cterm {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) (w : ℂ) : ℂ :=
  χ (p : ZMod N) * term p w

lemma div_cpow_eq_cterm {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) (w : ℂ) :
    χ (p : ZMod N) / (p : ℂ) ^ (1 + w) = cterm χ p w := by
  rw [cterm, ← one_div_cpow_eq, mul_one_div]

lemma norm_cterm_le {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) (w : ℂ) :
    ‖cterm χ p w‖ ≤ ‖term p w‖ := by
  rw [cterm, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

lemma norm_cterm_le_of_le {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {w : ℂ} {δ : ℝ}
    (hw : δ ≤ w.re) : ‖cterm χ p w‖ ≤ (p : ℝ) ^ (-(1 + δ)) :=
  (norm_cterm_le χ p w).trans (norm_term_le_of_le p hw)

lemma summable_cterm {N : ℕ} (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : 0 < w.re) :
    Summable fun p : Nat.Primes => cterm χ p w :=
  Summable.of_norm_bounded (Nat.Primes.summable_rpow.2 (by linarith : -(1 + w.re) < -1))
    fun p : Nat.Primes => norm_cterm_le_of_le χ p le_rfl

lemma differentiableAt_term (p : Nat.Primes) (w : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => term p w) w :=
  ((differentiableAt_id.const_add 1).neg).const_cpow (Or.inl (Nat.cast_ne_zero.2 p.prop.ne_zero))

lemma differentiableAt_cterm {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) (w : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => cterm χ p w) w :=
  (differentiableAt_const _).mul (differentiableAt_term p w)

lemma differentiableOn_sumCterm {N : ℕ} (χ : DirichletCharacter ℂ N) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' p : Nat.Primes, cterm χ p w) {w : ℂ | δ < w.re} := by
  refine differentiableOn_tsum_of_summable_norm (u := fun p : Nat.Primes => (p : ℝ) ^ (-(1 + δ)))
    (Nat.Primes.summable_rpow.2 (by linarith)) (fun p : Nat.Primes => ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun (p : Nat.Primes) (w : ℂ) (hw : w ∈ {w : ℂ | δ < w.re}) =>
      norm_cterm_le_of_le χ p hw.out.le)
  intro (w : ℂ) (_ : w ∈ {w : ℂ | δ < w.re})
  exact (differentiableAt_cterm χ p w).differentiableWithinAt

lemma continuousOn_sumCterm {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ContinuousOn (fun w : ℂ => ∑' p : Nat.Primes, cterm χ p w) {w : ℂ | 0 < w.re} := by
  intro (w : ℂ) (hw : w ∈ {w : ℂ | 0 < w.re})
  have hw' : (0 : ℝ) < w.re := hw
  have hδ : (0 : ℝ) < w.re / 2 := by linarith
  refine ContinuousAt.continuousWithinAt ?_
  refine ((differentiableOn_sumCterm χ hδ).differentiableAt ?_).continuousAt
  exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by show w.re / 2 < w.re; linarith)

/-! ### The terms `-log(1 - χ(p)p^{-(1+w)}) - χ(p)p^{-(1+w)}` -/

/-- The terms of `∑_p ∑_{k ≥ 2} χ(p)^k p^{-k(1+w)}/k`. -/
def rcterm {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) (w : ℂ) : ℂ :=
  -log (1 - cterm χ p w) - cterm χ p w

lemma norm_cterm_le_cst {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {w : ℂ}
    (hw : -(1 / 4) ≤ w.re) : ‖cterm χ p w‖ ≤ cst :=
  (norm_cterm_le χ p w).trans (norm_term_le_cst p hw)

lemma one_sub_cterm_mem {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {w : ℂ}
    (hw : -(1 / 4) ≤ w.re) : 1 - cterm χ p w ∈ slitPlane := by
  rw [sub_eq_add_neg]
  exact mem_slitPlane_of_norm_lt_one
    (by rw [norm_neg]; exact (norm_cterm_le_cst χ p hw).trans_lt cst_lt_one)

lemma norm_rcterm_le {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {w : ℂ}
    (hw : -(1 / 4) ≤ w.re) :
    ‖rcterm χ p w‖ ≤ (1 - cst)⁻¹ / 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  set z : ℂ := cterm χ p w with hz
  have hzc : ‖-z‖ ≤ cst := by rw [norm_neg]; exact norm_cterm_le_cst χ p hw
  have hz1 : ‖-z‖ < 1 := hzc.trans_lt cst_lt_one
  have h := norm_log_one_add_sub_self_le hz1
  have heq : rcterm χ p w = -(log (1 + -z) - -z) := by
    rw [rcterm, ← hz, ← sub_eq_add_neg]; ring
  rw [heq, norm_neg]
  refine h.trans ?_
  have hz34 : ‖-z‖ ≤ (p : ℝ) ^ (-(3 / 4) : ℝ) := by
    rw [norm_neg]
    refine (norm_cterm_le_of_le χ p hw).trans (le_of_eq ?_)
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

lemma summable_rcterm {N : ℕ} (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : -(1 / 4) ≤ w.re) :
    Summable fun p : Nat.Primes => rcterm χ p w :=
  Summable.of_norm_bounded summable_bound fun p : Nat.Primes => norm_rcterm_le χ p hw

lemma differentiableOn_sumRcterm {N : ℕ} (χ : DirichletCharacter ℂ N) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' p : Nat.Primes, rcterm χ p w)
      (Metric.ball (0 : ℂ) (1 / 4)) := by
  refine differentiableOn_tsum_of_summable_norm summable_bound (fun p : Nat.Primes => ?_)
    Metric.isOpen_ball
    (fun (p : Nat.Primes) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) =>
      norm_rcterm_le χ p (re_ge_of_mem_ball hw))
  intro (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4))
  refine DifferentiableAt.differentiableWithinAt ?_
  have ht := differentiableAt_cterm χ p w
  exact ((((differentiableAt_const 1).sub ht).clog
    (one_sub_cterm_mem χ p (re_ge_of_mem_ball hw))).neg).sub ht

/-! ### The Euler-product logarithm of `L(1+w, χ)` -/

/-- `log L(1+w, χ)` from the Euler product. -/
def logL {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -log (1 - cterm χ p w)

lemma exp_logL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : 0 < w.re) :
    exp (logL χ w) = DirichletCharacter.LFunction χ (1 + w) := by
  have hs : 1 < (1 + w).re := by simp; linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs]
  rfl

lemma logL_eq {N : ℕ} (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : 0 < w.re) :
    logL χ w = (∑' p : Nat.Primes, cterm χ p w) + ∑' p : Nat.Primes, rcterm χ p w := by
  rw [← (summable_cterm χ hw).tsum_add (summable_rcterm χ (by linarith))]
  refine tsum_congr fun p : Nat.Primes => ?_
  rw [rcterm]; ring

end DirichletPrimes

open DirichletPrimes

/-! ### The two cases -/

/-- **Principal character.** For the principal character mod `N ≥ 1`,
`∑_p χ(p) p^{-1-w} ≃ log(1/w)`: the sum is `∑_p p^{-1-w}` (`primeSum_holEquiv`) minus the finite
sum over `p ∣ N`. -/
theorem primeSum_principal (N : ℕ) (hN : 0 < N) :
    HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes,
        (1 : DirichletCharacter ℂ N) (p : ZMod N) / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => Complex.log (1 / w)) := by
  obtain ⟨r, hr, G, hGd, hG⟩ := SharpSmooth.primeSum_holEquiv
  -- the finitely many primes dividing `N`
  let T : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime
  let e : Nat.Primes → ℂ := fun p : Nat.Primes => 1 - (1 : DirichletCharacter ℂ N) (p : ZMod N)
  have he : ∀ p : Nat.Primes, p ∉ T → e p = 0 := by
    intro (p : Nat.Primes) (hp : p ∉ T)
    have hpN : ¬ (p : ℕ) ∣ N := by
      intro (hd : (p : ℕ) ∣ N)
      exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.prop, hd, hN.ne'⟩))
    have hu : IsUnit (((p : ℕ) : ZMod N)) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((Nat.Prime.coprime_iff_not_dvd p.prop).2 hpN)
    simp only [e, MulChar.one_apply hu, sub_self]
  let E : ℂ → ℂ := fun w : ℂ => ∑ p ∈ T, e p / (p : ℂ) ^ (1 + w)
  have hEd : Differentiable ℂ E := by
    intro (w : ℂ)
    refine DifferentiableAt.fun_sum fun (p : Nat.Primes) (_ : p ∈ T) => ?_
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    refine (differentiableAt_const _).div ?_ (by simp [hp0])
    exact ((differentiableAt_const _).add differentiableAt_id).const_cpow (Or.inl hp0)
  refine ⟨r, hr, fun w : ℂ => G w - E w, hGd.sub hEd.differentiableOn, ?_⟩
  intro (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) (hwre : 0 < w.re)
  have e₁ := hG w hw hwre
  have hs₁ : Summable (fun p : Nat.Primes => 1 / (p : ℂ) ^ (1 + w)) := by
    simp only [one_div_cpow_eq]; exact summable_term hwre
  have hsE : Summable (fun p : Nat.Primes => e p / (p : ℂ) ^ (1 + w)) :=
    summable_of_ne_finset_zero fun (p : Nat.Primes) (hp : p ∉ T) => by simp [he p hp]
  have hT : ∑' p : Nat.Primes, e p / (p : ℂ) ^ (1 + w) = E w :=
    tsum_eq_sum fun (p : Nat.Primes) (hp : p ∉ T) => by simp [he p hp]
  have hsplit : (fun p : Nat.Primes =>
      (1 : DirichletCharacter ℂ N) (p : ZMod N) / (p : ℂ) ^ (1 + w)) =
      fun p : Nat.Primes => 1 / (p : ℂ) ^ (1 + w) - e p / (p : ℂ) ^ (1 + w) := by
    funext (p : Nat.Primes); simp only [e]; ring
  beta_reduce at e₁ ⊢
  rw [hsplit, hs₁.tsum_sub hsE, hT, ← e₁]
  ring

/-- **Nonprincipal character.** For `χ ≠ 1` mod `N ≥ 1`, `∑_p χ(p) p^{-1-w} ≃ 0`: on `Re w > 0`
near `0` the sum is `D(a) + log(L(1+w, χ)/L(1, χ)) + log L(1, χ) - R(w)` for a constant `D(a)`,
where `R(w) = ∑_p ∑_{k ≥ 2} χ(p)^k p^{-k(1+w)}/k`. -/
theorem primeSum_nonprincipal {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    HolEquivAtZero (fun w : ℂ => ∑' p : Nat.Primes, χ (p : ZMod N) / (p : ℂ) ^ (1 + w))
      (fun _ : ℂ => (0 : ℂ)) := by
  set L : ℂ → ℂ := fun w : ℂ => DirichletCharacter.LFunction χ (1 + w) with hL
  have hLd : Differentiable ℂ L :=
    (DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.const_add 1)
  set c : ℂ := L 0 with hc
  have hc0 : c ≠ 0 := by
    simpa [hc, hL] using DirichletCharacter.LFunction_apply_one_ne_zero hχ
  -- the radius: `L(1+w, χ)` stays in the disc `|z - c| < |c|`, and `Re w > -1/4`
  obtain ⟨δ, hδ, hδL⟩ :=
    Metric.continuousAt_iff.1 hLd.continuous.continuousAt ‖c‖ (norm_pos_iff.2 hc0)
  set r : ℝ := min δ (1 / 4)
  have hr0 : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (1 / 4) := Metric.ball_subset_ball hr4
  have hGmem : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) r → L w / c ∈ slitPlane := by
    intro (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r)
    have h1 : dist (L w) c < ‖c‖ := hδL (lt_of_lt_of_le hw hrδ)
    rw [dist_eq_norm] at h1
    have h2 : ‖L w / c - 1‖ < 1 := by
      rw [show L w / c - 1 = (L w - c) / c by field_simp, norm_div]
      exact (div_lt_one (norm_pos_iff.2 hc0)).2 h1
    have := mem_slitPlane_of_norm_lt_one h2
    rwa [add_sub_cancel] at this
  have hLne : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) r → L w ≠ 0 := by
    intro (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) (h0 : L w = 0)
    have := slitPlane_ne_zero (hGmem w hw)
    rw [h0, zero_div] at this
    exact this rfl
  have hGdiff : DifferentiableOn ℂ (fun w : ℂ => log (L w / c)) (Metric.ball 0 r) :=
    fun (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) =>
      (((hLd w).div_const c).clog (hGmem w hw)).differentiableWithinAt
  have hRdiff := (differentiableOn_sumRcterm χ).mono hball
  -- the branch: `logL χ w - log(L w / c) - log c` lies in `2πiℤ` and is continuous on the
  -- connected set `U`, hence constant
  set U : Set ℂ := Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.re}
  set D : ℂ → ℂ := fun w : ℂ => logL χ w - log (L w / c) - log c with hD
  have hDcont : ContinuousOn D U := by
    have hlog : ContinuousOn (logL χ) U := by
      refine (((continuousOn_sumCterm χ).mono inter_subset_right).add
        (hRdiff.continuousOn.mono inter_subset_left)).congr fun (w : ℂ) (hw : w ∈ U) => ?_
      exact logL_eq χ hw.2
    exact (hlog.sub (hGdiff.continuousOn.mono inter_subset_left)).sub continuousOn_const
  have hDmaps : MapsTo D U (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ) := by
    intro (w : ℂ) (hw : w ∈ U)
    have hLw : L w ≠ 0 := hLne w hw.1
    have hexpL : exp (logL χ w) = L w := exp_logL χ hw.2
    have hexp : exp (D w) = 1 := by
      simp only [hD, exp_sub, hexpL, exp_log (div_ne_zero hLw hc0), exp_log hc0]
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
  refine ⟨r, hr0, fun w : ℂ => D a + log (L w / c) + log c - ∑' p : Nat.Primes, rcterm χ p w,
    (((differentiableOn_const (D a)).add hGdiff).add (differentiableOn_const (log c))).sub hRdiff,
    ?_⟩
  intro (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) (hre : 0 < w.re)
  have h1 : D w = D a := hpre.constant_of_mapsTo hdisc hDcont hDmaps ⟨hw, hre⟩ haU
  have h2 := logL_eq χ hre
  have h3 : D w = logL χ w - log (L w / c) - log c := rfl
  simp only [div_cpow_eq_cterm]
  linear_combination h1 - h2 - h3

open Classical in
/-- **`DirichletPrimeSum`** (`Interfaces5d.lean`). For a Dirichlet character `χ` mod `N ≥ 1`,
`∑_p χ(p) p^{-1-w} ≃ 1_{χ = 1} log(1/w)`. The decidability of `χ = 1` is classical, as in
`Interfaces5d.lean` (which opens `Classical`). -/
theorem dirichletPrimeSum (N : ℕ) (hN : 0 < N) (χ : DirichletCharacter ℂ N) :
    HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, χ (p : ZMod N) / (p : ℂ) ^ (1 + w))
      (fun w : ℂ => if χ = 1 then Complex.log (1 / w) else 0) := by
  by_cases hχ : χ = 1
  · have h : (fun w : ℂ => if χ = 1 then Complex.log (1 / w) else 0) =
        fun w : ℂ => Complex.log (1 / w) := by
      funext (w : ℂ); exact ite_eq_left hχ
    refine (congrArg (HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, χ (p : ZMod N) / (p : ℂ) ^ (1 + w))) h).mpr ?_
    subst hχ
    exact primeSum_principal N hN
  · have h : (fun w : ℂ => if χ = 1 then Complex.log (1 / w) else 0) = fun _ : ℂ => (0 : ℂ) := by
      funext (w : ℂ); exact ite_eq_right hχ
    refine (congrArg (HolEquivAtZero
      (fun w : ℂ => ∑' p : Nat.Primes, χ (p : ZMod N) / (p : ℂ) ^ (1 + w))) h).mpr ?_
    have : NeZero N := ⟨hN.ne'⟩
    exact primeSum_nonprincipal χ hχ

end

end LocalSigns
