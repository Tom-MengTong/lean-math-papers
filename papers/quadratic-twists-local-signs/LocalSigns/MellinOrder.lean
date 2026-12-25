import LocalSigns.Interfaces

/-!
# The Mellin transforms of the kernels (§2.2–§2.3, §3.1)

Proofs of three interfaces of `Interfaces.lean` for the paper:

* `mellinContAnalytic : MellinContAnalytic` (§2.2): the Mellin transform of `K - K₀ 1_{(0,1]}`
  is analytic at `0`. It is holomorphic on the strip `-ε < Re s < 1`
  (`mellin_differentiableAt_of_isBigO_rpow`).
* `adaptedBasis : AdaptedBasis` (§2.3, (2.9)). With `G_c(s) = s 𝓜K_c(s)`, analytic at `0`
  and real-linear in the coefficient vector `c`, the basis is built as in the manuscript: take a
  combination of minimal order, normalize its leading coefficient (real, since `G_c` is real on
  the real axis) to `1`, and continue in the subspace of higher order (`exists_adapted`, by
  induction on the dimension). The key fact, that `G_c` does not vanish near `0` for `c ≠ 0`
  (`Gfun_ne_top`), is proved by uniqueness of the Mellin transform: by the identity theorem
  the transform then vanishes on the whole strip, so by Mellin inversion on `Re s = 1/2`
  (`mellinInv_mellin_eq`) the combination vanishes at every point of continuity, that is
  off the countable set of jumps, hence a.e.; then `c = 0` by linear independence.
* `newformKernelsHyp : NewformKernelsHyp` (§3.1). Linear independence of the kernels
  `(hy)^{m₀} e^{-hy}` for distinct `h` is reduced to a polynomial in `t = e^{-y}` vanishing on
  `(0, 1)`. For (2.6), `⌈(κ - 1)/2⌉ ≤ 0` and the continued transform is analytic at `0`
  (`K₀ = 0`), so neither the explicit transform `h^{-s}Γ(m₀+s)` nor the Vandermonde argument
  is needed.

Every bound variable in a statement has an explicit type.
-/

namespace LocalSigns

open Real Filter Topology Set Asymptotics MeasureTheory Classical

noncomputable section

namespace MellinOrder

/-! ## Mellin transforms on a strip around `0` -/

/-- Data for the Mellin transform on the strip `-ε < Re s < 1`: integrability on compact
subintervals of `(0, ∞)`, `O(y^{-1})` at `∞`, `O(y^ε)` at `0`. -/
structure MellinOK (f : ℝ → ℂ) (ε : ℝ) : Prop where
  icc : ∀ a b : ℝ, 0 < a → IntegrableOn f (Icc a b)
  top : f =O[atTop] fun y : ℝ => y ^ (-1 : ℝ)
  bot : f =O[𝓝[>] 0] fun y : ℝ => y ^ ε

/-- The strip `-ε < Re s < 1`. -/
def strip (ε : ℝ) : Set ℂ := {s : ℂ | -ε < s.re ∧ s.re < 1}

lemma isOpen_strip (ε : ℝ) : IsOpen (strip ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma isPreconnected_strip (ε : ℝ) : IsPreconnected (strip ε) :=
  ((convex_halfSpace_re_gt (-ε)).inter (convex_halfSpace_re_lt 1)).isPreconnected

lemma zero_mem_strip {ε : ℝ} (hε : 0 < ε) : (0 : ℂ) ∈ strip ε :=
  ⟨by simp; linarith, by simp⟩

lemma locInt_of_icc {F : ℝ → ℂ} (h : ∀ a b : ℝ, 0 < a → IntegrableOn F (Icc a b)) :
    LocallyIntegrableOn F (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkc
  rcases k.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha, hamin⟩ := hkc.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hb, hbmax⟩ := hkc.exists_isMaxOn hne continuousOn_id
  exact (h a b (hk ha)).mono_set fun y hy => ⟨hamin hy, hbmax hy⟩

lemma MellinOK.loc {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) : LocallyIntegrableOn f (Ioi 0) :=
  locInt_of_icc hf.icc

lemma MellinOK.convergent {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) {s : ℂ} (hs : s ∈ strip ε) :
    MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow (a := 1) (b := -ε) hf.loc hf.top hs.2
    (by simpa using hf.bot) hs.1

lemma MellinOK.differentiableOn {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) :
    DifferentiableOn ℂ (mellin f) (strip ε) := fun _ hs =>
  (mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -ε) hf.loc hf.top hs.2
    (by simpa using hf.bot) hs.1).differentiableWithinAt

lemma MellinOK.analyticOnNhd {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) :
    AnalyticOnNhd ℂ (mellin f) (strip ε) :=
  hf.differentiableOn.analyticOnNhd (isOpen_strip ε)

lemma MellinOK.analyticAt {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) (hε : 0 < ε) :
    AnalyticAt ℂ (mellin f) 0 :=
  hf.analyticOnNhd 0 (zero_mem_strip hε)

lemma MellinOK.mono {f : ℝ → ℂ} {ε ε' : ℝ} (hf : MellinOK f ε) (h : ε' ≤ ε) :
    MellinOK f ε' := by
  refine ⟨hf.icc, hf.top, hf.bot.trans ?_⟩
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le h

lemma MellinOK.sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) {f : ι → ℝ → ℂ} {ε : ℝ}
    (hf : ∀ i ∈ S, MellinOK (f i) ε) : MellinOK (fun y : ℝ => ∑ i ∈ S, a i * f i y) ε := by
  refine ⟨fun a' b' ha' => ?_, ?_, ?_⟩
  · exact integrable_finsetSum S fun i hi => ((hf i hi).icc a' b' ha').const_mul (a i)
  · exact IsBigO.fun_sum fun i hi => (hf i hi).top.const_mul_left (a i)
  · exact IsBigO.fun_sum fun i hi => (hf i hi).bot.const_mul_left (a i)

lemma mellin_sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ → ℂ) (s : ℂ)
    (hf : ∀ i ∈ S, MellinConvergent (f i) s) :
    mellin (fun t : ℝ => ∑ i ∈ S, a i * f i t) s = ∑ i ∈ S, a i * mellin (f i) s := by
  unfold mellin
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1; ext t; ring
  · intro i hi
    have := (hf i hi).const_mul (a i)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]; ring

/-- Mellin uniqueness: if `𝓜f` vanishes on a punctured neighbourhood of `0`, then `f` vanishes
at every point of continuity in `(0, ∞)` (identity theorem on the strip, then Mellin
inversion on the line `Re s = 1/2`). -/
lemma MellinOK.eq_zero {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) (hε : 0 < ε)
    (h0 : ∃ᶠ (s : ℂ) in 𝓝[≠] (0 : ℂ), mellin f s = 0) {x : ℝ} (hx : 0 < x)
    (hcont : ContinuousAt f x) : f x = 0 := by
  have hU := hf.analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isPreconnected_strip ε) (zero_mem_strip hε) h0
  have hline : ∀ t : ℝ, mellin f (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = 0 := by
    intro t
    apply hU
    constructor <;> simp <;> linarith
  have hconv : MellinConvergent f ((1 / 2 : ℝ) : ℂ) :=
    hf.convergent ⟨by simp; linarith, by simp; norm_num⟩
  have hvert : Complex.VerticalIntegrable (mellin f) (1 / 2 : ℝ) := by
    unfold Complex.VerticalIntegrable
    simp only [hline]
    exact integrable_zero _ _ _
  rw [← mellinInv_mellin_eq (1 / 2 : ℝ) f hx hconv hvert hcont]
  unfold mellinInv
  simp only [hline, smul_zero, integral_zero]

/-- The Mellin transform of a real function is real on the real axis. -/
lemma mellin_ofReal_im (g : ℝ → ℝ) (x : ℝ) : (mellin (fun y : ℝ => (g y : ℂ)) x).im = 0 := by
  have : mellin (fun y : ℝ => (g y : ℂ)) x = ((∫ t in Ioi (0 : ℝ), t ^ (x - 1) * g t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
    push_cast; ring_nf
  rw [this, Complex.ofReal_im]

/-! ## Piecewise continuous kernels -/

lemma countable_of_pwc {E : Set ℝ} (hE : E ⊆ Ioi 0)
    (hfin : ∀ a b : ℝ, 0 < a → (E ∩ Icc a b).Finite) : E.Countable := by
  have hsub : E ⊆ ⋃ n : ℕ, E ∩ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    intro e he
    have he0 : 0 < e := hE he
    obtain ⟨n, hn⟩ := exists_nat_gt (max e e⁻¹)
    have h1 : e < n := lt_of_le_of_lt (le_max_left _ _) hn
    have h2 : e⁻¹ < n := lt_of_le_of_lt (le_max_right _ _) hn
    refine mem_iUnion.2 ⟨n, he, ?_, by linarith⟩
    rw [div_le_iff₀ (by positivity)]
    have : e * e⁻¹ = 1 := mul_inv_cancel₀ he0.ne'
    nlinarith
  exact (countable_iUnion fun n => (hfin _ _ (by positivity)).countable).mono hsub

lemma diff_mem_nhds_of_pwc {E : Set ℝ} (hfin : ∀ a b : ℝ, 0 < a → (E ∩ Icc a b).Finite)
    {x : ℝ} (hx : 0 < x) (hxE : x ∉ E) : Ioi 0 \ E ∈ 𝓝 x := by
  have hS : (E ∩ Icc (x / 2) (2 * x)).Finite := hfin _ _ (by positivity)
  have h1 : (E ∩ Icc (x / 2) (2 * x))ᶜ ∈ 𝓝 x := hS.isClosed.compl_mem_nhds fun h => hxE h.1
  have h2 : Ioo (x / 2) (2 * x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [h1, h2] with y hy1 hy2
  exact ⟨lt_trans (by positivity) hy2.1, fun hyE => hy1 ⟨hyE, hy2.1.le, hy2.2.le⟩⟩

lemma continuousAt_of_pwc {K : ℝ → ℝ} {E : Set ℝ}
    (hfin : ∀ a b : ℝ, 0 < a → (E ∩ Icc a b).Finite)
    (hcont : ContinuousOn K (Ioi 0 \ E)) {x : ℝ} (hx : 0 < x) (hxE : x ∉ E) :
    ContinuousAt K x :=
  hcont.continuousAt (diff_mem_nhds_of_pwc hfin hx hxE)

lemma integrableOn_Icc_of_pwc {K : ℝ → ℝ}
    (hbdd : ∀ a b : ℝ, 0 < a → ∃ C : ℝ, ∀ y ∈ Icc a b, |K y| ≤ C)
    (hpwc : PiecewiseContinuousOnPos K) {a b : ℝ} (ha : 0 < a) : IntegrableOn K (Icc a b) := by
  obtain ⟨E, -, hfin, hcont, -⟩ := hpwc
  obtain ⟨C, hC⟩ := hbdd a b ha
  have hnull : volume (E ∩ Icc a b) = 0 := (hfin a b ha).measure_zero _
  have hmeas : AEStronglyMeasurable K (volume.restrict (Icc a b)) := by
    have h1 : AEStronglyMeasurable K (volume.restrict (Icc a b \ (E ∩ Icc a b))) :=
      (hcont.mono fun (y : ℝ) (hy : y ∈ Icc a b \ (E ∩ Icc a b)) =>
        ⟨lt_of_lt_of_le ha hy.1.1, fun h => hy.2 ⟨h, hy.1⟩⟩).aestronglyMeasurable
        (measurableSet_Icc.diff (hfin a b ha).measurableSet)
    rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self hnull)] at h1
  refine IntegrableOn.of_bound measure_Icc_lt_top hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simpa [Real.norm_eq_abs] using hC y hy

/-- The function `K - K₀ 1_{(0,1]}`, whose Mellin transform is the regular part of `𝓜K`. -/
def regPart (K : ℝ → ℝ) (K0 : ℝ) : ℝ → ℂ :=
  fun y : ℝ => ((K y - K0 * (Ioc (0 : ℝ) 1).indicator 1 y : ℝ) : ℂ)

lemma mellinOK_regPart {K : ℝ → ℝ} {K0 : ℝ}
    (hbdd : ∀ a b : ℝ, 0 < a → ∃ C : ℝ, ∀ y ∈ Icc a b, |K y| ≤ C)
    (hpwc : PiecewiseContinuousOnPos K) {ε : ℝ}
    (hbot : (fun y : ℝ => K y - K0) =O[𝓝[>] 0] fun y : ℝ => y ^ ε)
    (htop : K =O[atTop] fun y : ℝ => y ^ (-1 : ℝ)) : MellinOK (regPart K K0) ε := by
  unfold regPart
  refine ⟨fun a b ha => ?_, ?_, ?_⟩
  · have hind : IntegrableOn (fun y : ℝ => K0 * (Ioc (0 : ℝ) 1).indicator 1 y) (Icc a b) := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((measurable_const.mul (measurable_one.indicator measurableSet_Ioc)).aestronglyMeasurable)
        |K0| ?_
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Ioc (0 : ℝ) 1
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    exact ((integrableOn_Icc_of_pwc hbdd hpwc ha).sub hind).ofReal
  · refine Complex.isBigO_ofReal_left.mpr (htop.congr' ?_ EventuallyEq.rfl)
    filter_upwards [eventually_gt_atTop 1] with y hy
    have : y ∉ Ioc (0 : ℝ) 1 := fun h => (not_le.2 hy) h.2
    simp [indicator_of_notMem this]
  · refine Complex.isBigO_ofReal_left.mpr (hbot.congr' ?_ EventuallyEq.rfl)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    have : y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
    simp [indicator_of_mem this]

/-! ## Orders at `0` and the adapted basis, abstractly -/

lemma ord_eq_iff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {n : ℕ} :
    analyticOrderAt f 0 = n ↔
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ f =ᶠ[𝓝 0] fun s : ℂ => s ^ n * g s := by
  rw [hf.analyticOrderAt_eq_natCast]
  simp [sub_zero, smul_eq_mul, EventuallyEq]

lemma le_ord_iff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {n : ℕ} :
    (n : ℕ∞) ≤ analyticOrderAt f 0 ↔
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 0] fun s : ℂ => s ^ n * g s := by
  rw [natCast_le_analyticOrderAt hf]
  simp [sub_zero, smul_eq_mul, EventuallyEq]

/-- A leading coefficient of a function real on the real axis is real. -/
lemma lead_im_zero {f g : ℂ → ℂ} {n : ℕ} (hg : ContinuousAt g 0)
    (hfg : f =ᶠ[𝓝 0] fun s : ℂ => s ^ n * g s) (hre : ∀ x : ℝ, (f x).im = 0) :
    (g 0).im = 0 := by
  have hof : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have h1 : Tendsto (fun x : ℝ => g (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) :=
    (hg.tendsto.comp hof).mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), f x = (x : ℂ) ^ n * g x := hof.eventually hfg
  have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (g (x : ℂ)).im = 0 := by
    filter_upwards [self_mem_nhdsWithin, h3.filter_mono nhdsWithin_le_nhds] with x hx hfx
    have := hre x
    rw [hfx, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hx)
  have h4 := (Complex.continuous_im.tendsto _).comp h1
  exact tendsto_nhds_unique h4 (tendsto_const_nhds.congr' (h2.mono fun x hx => hx.symm))

/-- **The adapted basis, abstractly.** Let `G` be a real-linear family of functions analytic at
`0`, real on the real axis, none of which (except `G 0`) vanishes near `0`. Then every subspace of
dimension `k` has a basis whose orders at `0` are strictly increasing, with leading coefficients
`1`. -/
theorem exists_adapted {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (G : V →ₗ[ℝ] (ℂ → ℂ)) (han : ∀ c : V, AnalyticAt ℂ (G c) 0)
    (hne : ∀ c : V, c ≠ 0 → analyticOrderAt (G c) 0 ≠ ⊤)
    (hre : ∀ (c : V) (x : ℝ), (G c x).im = 0) :
    ∀ (k : ℕ) (U : Submodule ℝ V), Module.finrank ℝ U = k →
      ∃ (b : Fin k → V) (q : Fin k → ℕ), (∀ i : Fin k, b i ∈ U) ∧ LinearIndependent ℝ b ∧
        StrictMono q ∧ ∀ i : Fin k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧
          G (b i) =ᶠ[𝓝 0] fun s : ℂ => s ^ q i * g s := by
  intro k
  induction k with
  | zero =>
    intro U _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, linearIndependent_empty_type,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro U hU
    have hUne : U ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hU
      exact Nat.succ_ne_zero k hU.symm
    obtain ⟨c, hcU, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    have hex : ∃ n : ℕ, ∃ c ∈ U, c ≠ 0 ∧ analyticOrderAt (G c) 0 = n :=
      ⟨(analyticOrderAt (G c) 0).toNat, c, hcU, hc0, (ENat.natCast_toNat (hne c hc0)).symm⟩
    set n₀ : ℕ := Nat.find hex with hn₀
    obtain ⟨c₁, hc₁U, hc₁0, hc₁ord⟩ := Nat.find_spec hex
    rw [← hn₀] at hc₁ord
    have hmin : ∀ c ∈ U, (n₀ : ℕ∞) ≤ analyticOrderAt (G c) 0 := by
      intro c hcU
      by_cases hc : c = 0
      · simp [hc]
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hne c hc)
        rw [← hm]
        exact_mod_cast Nat.find_min' hex ⟨c, hcU, hc, hm.symm⟩
    -- the normalized kernel `c₀` of minimal order
    obtain ⟨g₁, hg₁, hg₁0, hfg₁⟩ := (ord_eq_iff (han c₁)).1 hc₁ord
    have hg₁re : (g₁ 0).im = 0 := lead_im_zero hg₁.continuousAt hfg₁ (hre c₁)
    set a : ℝ := (g₁ 0).re with ha_def
    have ha : (a : ℂ) = g₁ 0 := Complex.ext (by simp [a]) (by simp [hg₁re])
    have ha0 : a ≠ 0 := by
      intro h; apply hg₁0; rw [← ha, h]; simp
    set c₀ : V := a⁻¹ • c₁ with hc₀_def
    have hc₀U : c₀ ∈ U := U.smul_mem _ hc₁U
    set g₀ : ℂ → ℂ := fun s : ℂ => ((a⁻¹ : ℝ) : ℂ) * g₁ s with hg₀_def
    have hg₀ : AnalyticAt ℂ g₀ 0 := analyticAt_const.mul hg₁
    have hg₀1 : g₀ 0 = 1 := by
      simp only [g₀, ← ha]; push_cast
      exact inv_mul_cancel₀ (by exact_mod_cast ha0)
    have hfg₀ : G c₀ =ᶠ[𝓝 0] fun s : ℂ => s ^ n₀ * g₀ s := by
      filter_upwards [hfg₁] with s hs
      simp only [c₀, map_smul, Pi.smul_apply, hs, g₀, Complex.real_smul]
      ring
    have hc₀ord : analyticOrderAt (G c₀) 0 = n₀ :=
      (ord_eq_iff (han c₀)).2 ⟨g₀, hg₀, by rw [hg₀1]; exact one_ne_zero, hfg₀⟩
    -- the subspace of higher order
    let U' : Submodule ℝ V :=
      { carrier := {c : V | c ∈ U ∧ ((n₀ + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (G c) 0}
        add_mem' := by
          rintro c c' ⟨hc, hco⟩ ⟨hc', hco'⟩
          refine ⟨U.add_mem hc hc', ?_⟩
          rw [map_add]
          exact le_trans (le_min hco hco') le_analyticOrderAt_add
        zero_mem' := ⟨U.zero_mem, by simp⟩
        smul_mem' := by
          rintro r c ⟨hc, hco⟩
          refine ⟨U.smul_mem r hc, ?_⟩
          obtain ⟨h, hh, hfh⟩ := (le_ord_iff (han c)).1 hco
          refine (le_ord_iff (han _)).2 ⟨fun s : ℂ => (r : ℂ) * h s, analyticAt_const.mul hh, ?_⟩
          filter_upwards [hfh] with s hs
          simp only [map_smul, Pi.smul_apply, hs, Complex.real_smul]
          ring }
    have hU'U : U' ≤ U := fun c hc => hc.1
    have hc₀U' : c₀ ∉ U' := by
      rintro ⟨-, hle⟩
      rw [hc₀ord] at hle
      norm_cast at hle
      omega
    have hsplit : ∀ c ∈ U, ∃ μ : ℝ, c - μ • c₀ ∈ U' := by
      intro c hcU
      obtain ⟨h, hh, hfh⟩ := (le_ord_iff (han c)).1 (hmin c hcU)
      have hhre : (h 0).im = 0 := lead_im_zero hh.continuousAt hfh (hre c)
      refine ⟨(h 0).re, U.sub_mem hcU (U.smul_mem _ hc₀U), ?_⟩
      set k₁ : ℂ → ℂ := fun s : ℂ => h s - (((h 0).re : ℝ) : ℂ) * g₀ s with hk₁_def
      have hk₁ : AnalyticAt ℂ k₁ 0 := hh.sub (analyticAt_const.mul hg₀)
      have hk₁0 : k₁ 0 = 0 := by
        simp only [k₁, hg₀1, mul_one]
        apply Complex.ext <;> simp [hhre]
      have hk₁ord : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt k₁ 0 := by
        rw [Nat.cast_one, Order.one_le_iff_ne_zero]
        exact analyticOrderAt_ne_zero.2 ⟨hk₁, hk₁0⟩
      obtain ⟨k', hk', hfk'⟩ := (le_ord_iff hk₁).1 hk₁ord
      refine (le_ord_iff (han _)).2 ⟨k', hk', ?_⟩
      filter_upwards [hfh, hfg₀, hfk'] with s h1 h2 h3
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, h1, h2, Complex.real_smul]
      have h3' : h s - (((h 0).re : ℝ) : ℂ) * g₀ s = s * k' s := by simpa [k₁] using h3
      rw [pow_succ, mul_assoc, ← h3']
      ring
    have hUeq : U = U' ⊔ Submodule.span ℝ {c₀} := by
      apply le_antisymm
      · intro c hcU
        obtain ⟨μ, hμ⟩ := hsplit c hcU
        exact Submodule.mem_sup.2 ⟨c - μ • c₀, hμ, μ • c₀,
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c₀), sub_add_cancel _ _⟩
      · exact sup_le hU'U (Submodule.span_le.2 (Set.singleton_subset_iff.2 hc₀U))
    have hU' : Module.finrank ℝ U' = k := by
      have := Submodule.finrank_sup_span_singleton hc₀U'
      rw [← hUeq, hU] at this
      omega
    obtain ⟨b', q', hb'U, hb'li, hq', hb'g⟩ := ih U' hU'
    have hq'gt : ∀ i : Fin k, n₀ < q' i := by
      intro i
      obtain ⟨g, hg, hg1, hfg⟩ := hb'g i
      have h1 : analyticOrderAt (G (b' i)) 0 = q' i :=
        (ord_eq_iff (han _)).2 ⟨g, hg, by rw [hg1]; exact one_ne_zero, hfg⟩
      have h2 := (hb'U i).2
      rw [h1] at h2
      norm_cast at h2
    refine ⟨Fin.cons c₀ b', Fin.cons n₀ q', ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀U
      · simpa using hU'U (hb'U i)
    · rw [linearIndependent_finCons]
      refine ⟨hb'li, fun hmem => hc₀U' ?_⟩
      exact Submodule.span_le.2 (Set.range_subset_iff.2 hb'U) hmem
    · exact Fin.strictMono_cons.2 ⟨hq'gt, hq'⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨g₀, hg₀, hg₀1, by simpa using hfg₀⟩
      · simpa using hb'g i

/-! ## The kernel spaces -/

section KernelSpace

variable {m : ℕ} (W : KernelData m) (j : Fin m)

lemma mellinCont_eq (c : Fin (W.r j) → ℝ) (s : ℂ) :
    W.mellinCont j c s =
      mellin (regPart (W.comb j c) (W.comb0 j c)) s + (W.comb0 j c : ℂ) / s := rfl

lemma regPart_comb (c : Fin (W.r j) → ℝ) :
    regPart (W.comb j c) (W.comb0 j c) =
      fun y : ℝ => ∑ l, (c l : ℂ) * regPart (W.K j l) (W.K0 j l) y := by
  funext y
  simp only [regPart, KernelData.comb, KernelData.comb0]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma mellin_regPart_im (K : ℝ → ℝ) (K0 x : ℝ) : (mellin (regPart K K0) x).im = 0 :=
  mellin_ofReal_im _ x

variable {W} in
/-- A common exponent `ε` for all basis kernels. -/
lemma exists_eps (hW : W.AnalyticHyp) (j : Fin m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : Fin (W.r j), MellinOK (regPart (W.K j l) (W.K0 j l)) ε := by
  choose ε hε hO using hW.atZero j
  have : Nonempty (Fin (W.r j)) := ⟨⟨0, hW.pos j⟩⟩
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min ε
  refine ⟨ε l₀, hε l₀, fun l => ?_⟩
  exact (mellinOK_regPart (hW.locBdd j l) (hW.pwc j l) (hO l)
    (hW.atTop j l 1 one_pos)).mono (hl₀ l)

lemma mellinOK_comb {ε : ℝ} (hok : ∀ l : Fin (W.r j), MellinOK (regPart (W.K j l) (W.K0 j l)) ε)
    (c : Fin (W.r j) → ℝ) : MellinOK (regPart (W.comb j c) (W.comb0 j c)) ε := by
  rw [regPart_comb]
  exact MellinOK.sum _ _ fun l _ => hok l

/-- `s 𝓜K(s)` for the combination `c`, written linearly in `c`. -/
def Gfun (c : Fin (W.r j) → ℝ) (s : ℂ) : ℂ :=
  ∑ l, (c l : ℂ) * (s * mellin (regPart (W.K j l) (W.K0 j l)) s + (W.K0 j l : ℂ))

/-- `Gfun` as a real-linear map. -/
def Gmap : (Fin (W.r j) → ℝ) →ₗ[ℝ] (ℂ → ℂ) where
  toFun c := Gfun W j c
  map_add' c c' := by
    funext s
    simp [Gfun, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext s
    simp [Gfun, Finset.mul_sum, mul_assoc]

lemma Gfun_eq {ε : ℝ} (hok : ∀ l : Fin (W.r j), MellinOK (regPart (W.K j l) (W.K0 j l)) ε)
    (c : Fin (W.r j) → ℝ) {s : ℂ} (hs : s ∈ strip ε) :
    Gfun W j c s = s * mellin (regPart (W.comb j c) (W.comb0 j c)) s + (W.comb0 j c : ℂ) := by
  rw [regPart_comb, mellin_sum _ _ _ _ (fun l _ => (hok l).convergent hs)]
  simp only [Gfun, KernelData.comb0]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma Gfun_analyticAt {ε : ℝ} (hε : 0 < ε)
    (hok : ∀ l : Fin (W.r j), MellinOK (regPart (W.K j l) (W.K0 j l)) ε)
    (c : Fin (W.r j) → ℝ) : AnalyticAt ℂ (Gfun W j c) 0 := by
  unfold Gfun
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_const.mul ((analyticAt_id.mul ((hok l).analyticAt hε)).add analyticAt_const)

lemma Gfun_im (c : Fin (W.r j) → ℝ) (x : ℝ) : (Gfun W j c x).im = 0 := by
  unfold Gfun
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [Complex.mul_im, mellin_regPart_im]

variable {W} in
/-- **Uniqueness of the Mellin transform**: a nonzero combination does not have all its Laurent
coefficients at `0` equal to zero. -/
lemma Gfun_ne_top (hW : W.AnalyticHyp) {ε : ℝ} (hε : 0 < ε)
    (hok : ∀ l : Fin (W.r j), MellinOK (regPart (W.K j l) (W.K0 j l)) ε)
    (c : Fin (W.r j) → ℝ) (hc : c ≠ 0) : analyticOrderAt (Gfun W j c) 0 ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have hstrip : strip ε ∈ 𝓝 (0 : ℂ) := (isOpen_strip ε).mem_nhds (zero_mem_strip hε)
  have hok_c := mellinOK_comb W j hok c
  have h0 : W.comb0 j c = 0 := by
    have h1 := htop.self_of_nhds
    rw [Gfun_eq W j hok c (zero_mem_strip hε)] at h1
    simpa using h1
  have hfreq : ∃ᶠ (s : ℂ) in 𝓝[≠] (0 : ℂ),
      mellin (regPart (W.comb j c) (W.comb0 j c)) s = 0 := by
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin, (htop.and hstrip).filter_mono nhdsWithin_le_nhds] with
      s hs h12
    have h1 := h12.1
    rw [Gfun_eq W j hok c h12.2] at h1
    rw [h0] at h1 ⊢
    have hs' : s ≠ 0 := hs
    simpa [hs'] using h1
  choose E hE hfin hcont _ using fun l : Fin (W.r j) => hW.pwc j l
  have hcount : (⋃ l, E l).Countable :=
    countable_iUnion fun l => countable_of_pwc (hE l) (hfin l)
  apply hc
  apply hW.indep j c
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)] with x hxE hx
  have hxE' : ∀ l, x ∉ E l := fun l h => hxE (mem_iUnion.2 ⟨l, h⟩)
  have hcx : ContinuousAt (W.comb j c) x := by
    unfold KernelData.comb
    exact tendsto_finsetSum _ fun l _ =>
      continuousAt_const.mul (continuousAt_of_pwc (hfin l) (hcont l) hx (hxE' l))
  have hreg : regPart (W.comb j c) (W.comb0 j c) = fun y : ℝ => ((W.comb j c y : ℝ) : ℂ) := by
    funext y
    simp [regPart, h0]
  have hcx' : ContinuousAt (regPart (W.comb j c) (W.comb0 j c)) x := by
    rw [hreg]
    exact Complex.continuous_ofReal.continuousAt.comp hcx
  have := hok_c.eq_zero hε hfreq hx hcx'
  rw [hreg] at this
  simpa using this

end KernelSpace

end MellinOrder

open MellinOrder in
/-- **§2.2.** The Mellin transform of `K - K₀ 1_{(0,1]}` is analytic at `0`. -/
theorem mellinContAnalytic : MellinContAnalytic := by
  intro K K0 hbdd hpwc ⟨ε, hε, hbot⟩ htop
  exact (mellinOK_regPart hbdd hpwc hbot (htop 1 one_pos)).analyticAt hε

open MellinOrder in
/-- **The adapted basis (2.9).** -/
theorem adaptedBasis : AdaptedBasis := by
  intro m W hW j
  obtain ⟨ε, hε, hok⟩ := exists_eps hW j
  obtain ⟨b, q, -, hli, hq, hg⟩ := exists_adapted (Gmap W j) (fun c => Gfun_analyticAt W j hε hok c)
    (fun c hc => Gfun_ne_top j hW hε hok c hc) (fun c x => Gfun_im W j c x) (W.r j) ⊤ (by simp)
  refine ⟨b, fun l => (q l : ℤ) - 1, hli, fun i i' hii' => ?_, fun l => ?_⟩
  · have := hq hii'
    simp only
    omega
  · obtain ⟨g, hg0, hg1, hfg⟩ := hg l
    refine ⟨g, hg0, hg1, ?_⟩
    have hstrip : strip ε ∈ 𝓝 (0 : ℂ) := (isOpen_strip ε).mem_nhds (zero_mem_strip hε)
    filter_upwards [self_mem_nhdsWithin, (hfg.and hstrip).filter_mono nhdsWithin_le_nhds] with
      s hs h12
    have hs' : s ≠ 0 := hs
    have h1 : Gfun W j (b l) s = s ^ q l * g s := h12.1
    have h3 := Gfun_eq W j hok (b l) h12.2
    rw [h1] at h3
    rw [mellinCont_eq, zpow_sub_one₀ hs', zpow_natCast]
    field_simp
    linear_combination -h3


open MellinOrder in
/-- **§3.1: the kernels of Theorem 1.1.** The kernels `(hy)^{m₀} e^{-hy}` for distinct `h ≥ 1`
satisfy the kernel hypotheses, and (2.6) holds when `κ_j ≤ 1`. -/
theorem newformKernelsHyp : NewformKernelsHyp := by
  intro m A W m₀ h hm₀ hpos hh hinj hκ hK hK0
  have hKfun : ∀ (j : Fin m) (l : Fin (W.r j)),
      W.K j l = fun y : ℝ => ((h j l : ℝ) * y) ^ m₀ * Real.exp (-((h j l : ℝ) * y)) :=
    fun j l => funext (hK j l)
  have hcont : ∀ (j : Fin m) (l : Fin (W.r j)), Continuous (W.K j l) := by
    intro j l
    rw [hKfun j l]
    fun_prop
  have hlocBdd : ∀ (j : Fin m) (l : Fin (W.r j)) (a b : ℝ), 0 < a →
      ∃ C : ℝ, ∀ y ∈ Icc a b, |W.K j l y| ≤ C := by
    intro j l a b _
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont j l).continuousOn
    exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
  have hpwc : ∀ (j : Fin m) (l : Fin (W.r j)), PiecewiseContinuousOnPos (W.K j l) := fun j l =>
    ⟨∅, empty_subset _, fun _ _ _ => by simp, (hcont j l).continuousOn, by simp⟩
  have hatZero : ∀ (j : Fin m) (l : Fin (W.r j)), ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ => W.K j l y - W.K0 j l) =O[𝓝[>] 0] fun y : ℝ => y ^ ε := by
    intro j l
    refine ⟨1, one_pos, IsBigO.of_bound ((h j l : ℝ) ^ m₀) ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    have hy0 : 0 ≤ y := hy.1.le
    have hh0 : (0 : ℝ) ≤ h j l := Nat.cast_nonneg _
    have he : Real.exp (-((h j l : ℝ) * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hp : y ^ m₀ ≤ y := pow_le_of_le_one hy0 hy.2.le (by omega)
    rw [hK, hK0, sub_zero, Real.rpow_one,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hh0 hy0) _) (Real.exp_pos _).le),
      Real.norm_of_nonneg hy0, mul_pow]
    calc (h j l : ℝ) ^ m₀ * y ^ m₀ * Real.exp (-((h j l : ℝ) * y))
        ≤ (h j l : ℝ) ^ m₀ * y ^ m₀ * 1 := by gcongr
      _ ≤ (h j l : ℝ) ^ m₀ * y := by rw [mul_one]; gcongr
  have hatTop : ∀ (j : Fin m) (l : Fin (W.r j)) (B : ℝ), 0 < B →
      W.K j l =O[atTop] fun y : ℝ => y ^ (-B) := by
    intro j l B _
    have hhpos : (0 : ℝ) < h j l := Nat.cast_pos.2 (hh j l)
    have hh0 : (0 : ℝ) ≤ h j l := hhpos.le
    have h1 := (isLittleO_exp_neg_mul_rpow_atTop hhpos (-B - m₀)).isBigO
    have h2 : (fun y : ℝ => ((h j l : ℝ) * y) ^ m₀) =O[atTop] fun y : ℝ => y ^ (m₀ : ℝ) := by
      refine IsBigO.of_bound ((h j l : ℝ) ^ m₀) ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [Real.rpow_natCast, mul_pow, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hh0,
        Real.norm_of_nonneg hy.le]
    refine (h2.mul h1).congr' ?_ ?_
    · filter_upwards with y
      rw [hK, neg_mul]
    · filter_upwards [eventually_gt_atTop 0] with y hy
      rw [← Real.rpow_add hy]
      congr 1
      ring
  have hindep : ∀ (j : Fin m) (c : Fin (W.r j) → ℝ),
      (W.comb j c =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] 0) → c = 0 := by
    intro j c hc
    have hcc : Continuous (W.comb j c) := by
      unfold KernelData.comb
      exact continuous_finsetSum _ fun l _ => continuous_const.mul (hcont j l)
    have heq : EqOn (W.comb j c) 0 (Ioi 0) :=
      Measure.eqOn_open_of_ae_eq hc isOpen_Ioi hcc.continuousOn continuousOn_const
    set P : Polynomial ℝ :=
      ∑ l, Polynomial.C (c l * (h j l : ℝ) ^ m₀) * Polynomial.X ^ (h j l) with hP_def
    have hP : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono ?_
      intro t ht
      obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = -Real.log t := ⟨_, rfl⟩
      have hy : 0 < y := by
        rw [hy_def, neg_pos]
        exact Real.log_neg ht.1 ht.2
      have hexp : Real.exp (-y) = t := by
        rw [hy_def, neg_neg, Real.exp_log ht.1]
      have h0 : W.comb j c y = 0 := heq hy
      simp only [KernelData.comb, hK] at h0
      have key : ∀ l : Fin (W.r j),
          c l * (((h j l : ℝ) * y) ^ m₀ * Real.exp (-((h j l : ℝ) * y))) =
            y ^ m₀ * (c l * (h j l : ℝ) ^ m₀ * t ^ (h j l)) := by
        intro l
        rw [← hexp, ← Real.exp_nat_mul, show ((h j l : ℕ) : ℝ) * -y = -((h j l : ℝ) * y) by ring]
        ring
      rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum] at h0
      show P.IsRoot t
      rw [Polynomial.IsRoot, hP_def, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hy.ne')
    funext l
    have hcoef := congrArg (fun p : Polynomial ℝ => p.coeff (h j l)) hP
    simp only [hP_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoef
    rw [Finset.sum_eq_single l (fun (l' : Fin (W.r j)) _ (hl' : l' ≠ l) =>
        ite_eq_right_iff.2 fun (e : h j l = h j l') => absurd (hinj j e.symm) hl')
      (fun hl => absurd (Finset.mem_univ l) hl)] at hcoef
    simp only [↓reduceIte] at hcoef
    have hhl : ((h j l : ℝ)) ^ m₀ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (hh j l).ne')
    simpa using (mul_eq_zero.1 hcoef).resolve_right hhl
  have hAH : W.AnalyticHyp := ⟨hpos, hlocBdd, hpwc, hatZero, hatTop, hindep⟩
  refine ⟨hpos, hlocBdd, hpwc, hatZero, hatTop, hindep, ?_⟩
  intro j c _
  obtain ⟨ε, hε, hok⟩ := exists_eps hAH j
  have h0 : W.comb0 j c = 0 := by simp [KernelData.comb0, hK0]
  have han : AnalyticAt ℂ (W.mellinCont j c) 0 := by
    have : W.mellinCont j c = mellin (regPart (W.comb j c) (W.comb0 j c)) := by
      funext s
      rw [mellinCont_eq, h0]
      simp
    rw [this]
    exact (mellinOK_comb W j hok c).analyticAt hε
  have hq₀ : ⌈(A.κ j - 1) / 2⌉ ≤ 0 := by
    apply Int.ceil_le.2
    have := hκ j
    push_cast
    linarith
  refine ⟨fun s : ℂ => s ^ (-⌈(A.κ j - 1) / 2⌉).toNat * W.mellinCont j c s,
    (analyticAt_id.pow _).mul han, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hs', Int.toNat_of_nonneg (by omega),
    add_neg_cancel, zpow_zero, one_mul]

end

end LocalSigns
