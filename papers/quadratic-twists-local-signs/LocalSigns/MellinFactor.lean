import LocalSigns.Interfaces2
import LocalSigns.MellinOrder

/-!
# The deterministic estimates of Proposition 5.3

Proofs of the two `MellinFactor.lean` interfaces of `Interfaces2.lean` for the paper:

* `mellinFactor : MellinFactor`. Write `F = KernelData.mellinCont` and `s = a(1+it)` with
  `a > 0`. On a punctured disc `0 < |s| < ρ` we have `F(s) = s^q g(s)`, so
  `a^{-q} F(s) = (1+it)^q g(s)` (`rescale`), and `|(1+it)^q| ≤ (2+|t|)^{q₊}`
  (`norm_line_zpow_le`).
  - Uniform convergence on `|t| ≤ R`: for `0 < a < δ/(1+|R|)` the point `s` lies in a punctured
    disc on which `|g - 1| < ε/(2+|R|)^{q₊}`.
  - Polynomial bound, for `0 < a ≤ 1/2`: if `|s| < ρ`, with `|g| ≤ 2` on the disc, the factor is
    at most `2(2+|t|)^{q₊}`. If `|s| ≥ ρ`, then `|𝓜(K - K₀1_{(0,1]})(s)| ≤ C₁` uniformly on
    `0 < Re s ≤ 1/2` (`mellin_bound`: `y^{σ-1} ≤ y^{-1} + y^{-1/2}`, and the Mellin integral
    converges absolutely at `s = 0` and `s = 1/2`), `|K₀/s| ≤ |K₀|/ρ`, and
    `a^{-q} ≤ ρ^{-q₊}(2+|t|)^{q₊}` (`zpow_neg_bound`, from `ρ ≤ a|1+it|` and `a ≤ 1`).
* `tailBound : TailBound`. Tonelli (`lintegral_lintegral_swap`) puts the expectation inside.
  In place of `E|R(t)| ≤ (E|R(t)|²)^{1/2}` we use `x ≤ 1 + x²` pointwise, so that
  `E|R(t)| ≤ 1 + K(2+|t|)^C` under a probability measure. With `m = ⌈C⌉₊` and
  `k = N + m + 3` in the decay of `ψ`, the integrand is at most
  `A (2+|t|)^{-3} ≤ A/(2+R) · (1+t²)⁻¹` on `|t| > R ≥ 0` (`tail_real`), and
  `∫ (1+t²)⁻¹ dt = π`. So `R₀ = max 0 (Aπ/ε)` works, where `A` depends only on `K`, `C`, `C'`,
  `N` and `ψ`.

Helper lemmas are in the namespace `LocalSigns.MellinFactor`. Every bound variable in a
statement has an explicit type.
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal

noncomputable section

namespace MellinFactor

open MellinOrder

lemma one_le_norm_line (t : ℝ) : 1 ≤ ‖1 + (t : ℂ) * I‖ := by
  have h := Complex.re_le_norm (1 + (t : ℂ) * I)
  simpa using h

lemma norm_line_le (t : ℝ) : ‖1 + (t : ℂ) * I‖ ≤ 1 + |t| := by
  calc ‖1 + (t : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = 1 + |t| := by simp

lemma line_ne_zero (t : ℝ) : (1 + (t : ℂ) * I) ≠ 0 := by
  intro h
  have := one_le_norm_line t
  rw [h, norm_zero] at this
  norm_num at this

/-- `‖(1+it)^q‖ ≤ (2+|t|)^{q₊}`. -/
lemma norm_line_zpow_le (t : ℝ) (q : ℤ) : ‖(1 + (t : ℂ) * I) ^ q‖ ≤ (2 + |t|) ^ q.toNat := by
  rw [norm_zpow]
  have h1 := one_le_norm_line t
  have h2 : ‖1 + (t : ℂ) * I‖ ≤ 2 + |t| := by linarith [norm_line_le t]
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Int.toNat_natCast]
    exact pow_le_pow_left₀ (by linarith) h2 n
  · rw [zpow_neg, zpow_natCast]
    calc (‖1 + (t : ℂ) * I‖ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
      _ ≤ (2 + |t|) ^ (-(n : ℤ)).toNat := one_le_pow₀ (by linarith [abs_nonneg t])

/-- For `0 < a ≤ 1` and `0 < ρ ≤ a x`: `a^{-q} ≤ ρ^{-q₊} x^{q₊}`. -/
lemma zpow_neg_bound {a ρ x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 < ρ) (hx : ρ ≤ a * x)
    (q : ℤ) : a ^ (-q) ≤ ρ⁻¹ ^ q.toNat * x ^ q.toNat := by
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · rw [Int.toNat_natCast, zpow_neg, zpow_natCast, ← mul_pow, ← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.2 ha.le)
    rw [inv_eq_one_div, div_le_iff₀ ha]
    calc (1 : ℝ) = ρ⁻¹ * ρ := (inv_mul_cancel₀ hρ.ne').symm
      _ ≤ ρ⁻¹ * (a * x) := by gcongr
      _ = ρ⁻¹ * x * a := by ring
  · have h0 : (-(n : ℤ)).toNat = 0 := by simp
    rw [neg_neg, zpow_natCast, h0, pow_zero, pow_zero, mul_one]
    exact pow_le_one₀ ha.le ha1

/-- A uniform bound for the Mellin transform on `0 < Re s ≤ 1/2`. -/
lemma mellin_bound {f : ℝ → ℂ} {ε : ℝ} (hf : MellinOK f ε) (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s : ℂ, 0 < s.re → s.re ≤ 1 / 2 → ‖mellin f s‖ ≤ C₁ := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := hf.loc.aestronglyMeasurable
  have h0 := hf.convergent (s := 0) (zero_mem_strip hε)
  have h12 := hf.convergent (s := ((1 / 2 : ℝ) : ℂ)) ⟨by simp; linarith, by simp; norm_num⟩
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hmeas] at h0 h12
  have h0' : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * ‖f t‖) (Ioi 0) := by
    convert h0 using 3; norm_num
  have h12' : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ) * ‖f t‖) (Ioi 0) := by
    convert h12 using 3; norm_num
  have hint : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * ‖f t‖ + t ^ (-(1 / 2) : ℝ) * ‖f t‖)
      (Ioi 0) := h0'.add h12'
  refine ⟨∫ t in Ioi 0, (t ^ (-1 : ℝ) * ‖f t‖ + t ^ (-(1 / 2) : ℝ) * ‖f t‖),
    setIntegral_nonneg measurableSet_Ioi fun t ht => ?_, fun s hs1 hs2 => ?_⟩
  · have ht' : (0 : ℝ) < t := ht
    positivity
  unfold mellin
  refine norm_integral_le_of_norm_le hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.sub_re, Complex.one_re]
  have hft := norm_nonneg (f t)
  rcases le_total t 1 with h | h
  · have h1 : t ^ (s.re - 1) ≤ t ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith)
    have h2 : 0 ≤ t ^ (-(1 / 2) : ℝ) * ‖f t‖ := mul_nonneg (rpow_nonneg ht'.le _) hft
    nlinarith
  · have h1 : t ^ (s.re - 1) ≤ t ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h2 : 0 ≤ t ^ (-1 : ℝ) * ‖f t‖ := mul_nonneg (rpow_nonneg ht'.le _) hft
    nlinarith

/-- `a^{-q} (a(1+it))^q g = (1+it)^q g` for `a > 0`. -/
lemma rescale (q : ℤ) (g : ℂ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (a : ℂ) ^ (-q) * (((a : ℂ) * (1 + (t : ℂ) * I)) ^ q * g ((a : ℂ) * (1 + (t : ℂ) * I))) =
      (1 + (t : ℂ) * I) ^ q * g ((a : ℂ) * (1 + (t : ℂ) * I)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [mul_zpow, zpow_neg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero q ha'),
    one_mul]

lemma point_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) : (a : ℂ) * (1 + (t : ℂ) * I) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast ha.ne') (line_ne_zero t)

lemma norm_point {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a : ℂ) * (1 + (t : ℂ) * I)‖ = a * ‖1 + (t : ℂ) * I‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]

end MellinFactor

open MellinOrder MellinFactor in
/-- **Proposition 5.3, the deterministic factor.** -/
theorem mellinFactor : MellinFactor := by
  intro m W hW j c q g hg hg1 hF
  have hgt : Tendsto g (𝓝 0) (𝓝 1) := hg1 ▸ hg.continuousAt.tendsto
  refine ⟨fun R => ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set B : ℝ := (2 + |R|) ^ q.toNat with hB_def
    have hB : 0 < B := by positivity
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        W.mellinCont j c s = s ^ q * g s ∧ dist (g s) 1 < ε / B :=
      hF.and ((hgt.eventually (Metric.ball_mem_nhds 1 (div_pos hε hB))).filter_mono
        nhdsWithin_le_nhds)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hpos : 0 < δ / (1 + |R|) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with a ha t ht
    have ha0 : 0 < a := ha.1
    have htR : |t| ≤ |R| := (abs_le.2 ⟨ht.1, ht.2⟩).trans (le_abs_self R)
    have hsδ : ‖(a : ℂ) * (1 + (t : ℂ) * I)‖ < δ := by
      rw [norm_point ha0]
      calc a * ‖1 + (t : ℂ) * I‖ ≤ a * (1 + |R|) := by
            gcongr; linarith [norm_line_le t]
        _ < δ := (lt_div_iff₀ (by positivity)).1 ha.2
    obtain ⟨hFs, hgs⟩ := hδs ⟨mem_ball_zero_iff.2 hsδ, point_ne_zero ha0 t⟩
    rw [hFs, rescale q g ha0 t, dist_eq_norm]
    rw [dist_eq_norm] at hgs
    set z : ℂ := (a : ℂ) * (1 + (t : ℂ) * I)
    have hzB : ‖(1 + (t : ℂ) * I) ^ q‖ ≤ B :=
      (norm_line_zpow_le t q).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    calc ‖(1 + (t : ℂ) * I) ^ q - (1 + (t : ℂ) * I) ^ q * g z‖
        = ‖(1 + (t : ℂ) * I) ^ q‖ * ‖g z - 1‖ := by
          rw [show (1 + (t : ℂ) * I) ^ q - (1 + (t : ℂ) * I) ^ q * g z =
            (1 + (t : ℂ) * I) ^ q * (1 - g z) by ring, norm_mul, norm_sub_rev]
      _ ≤ B * ‖g z - 1‖ := by gcongr
      _ < B * (ε / B) := by gcongr
      _ = ε := mul_div_cancel₀ ε hB.ne'
  · obtain ⟨ε, hε, hok⟩ := exists_eps hW j
    have hokc := mellinOK_comb W j hok c
    obtain ⟨C₁, hC₁0, hC₁⟩ := mellin_bound hokc hε
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), W.mellinCont j c s = s ^ q * g s ∧ dist (g s) 1 < 1 :=
      hF.and ((hgt.eventually (Metric.ball_mem_nhds 1 one_pos)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set K₀ : ℝ := W.comb0 j c with hK₀
    set N : ℕ := q.toNat with hN
    have hC0 : 0 ≤ (C₁ + |K₀| / ρ) * ρ⁻¹ ^ N := by positivity
    refine ⟨2 + (C₁ + |K₀| / ρ) * ρ⁻¹ ^ N, N, 1 / 2, by norm_num, fun a ha ha2 t => ?_⟩
    have hsne := point_ne_zero ha t
    have hu : 0 ≤ (2 + |t|) ^ N := by positivity
    have hu1 : 1 ≤ (2 + |t|) ^ N := one_le_pow₀ (by linarith [abs_nonneg t])
    by_cases hsρ : ‖(a : ℂ) * (1 + (t : ℂ) * I)‖ < ρ
    · obtain ⟨hFs, hgs⟩ := hρs ⟨mem_ball_zero_iff.2 hsρ, hsne⟩
      rw [hFs, rescale q g ha t, norm_mul]
      set z : ℂ := (a : ℂ) * (1 + (t : ℂ) * I)
      have hg2 : ‖g z‖ ≤ 2 := by
        rw [dist_eq_norm] at hgs
        calc ‖g z‖ = ‖(g z - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖g z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      calc ‖(1 + (t : ℂ) * I) ^ q‖ * ‖g z‖ ≤ (2 + |t|) ^ N * 2 :=
            mul_le_mul (norm_line_zpow_le t q) hg2 (norm_nonneg _) hu
        _ ≤ (2 + (C₁ + |K₀| / ρ) * ρ⁻¹ ^ N) * (2 + |t|) ^ N := by nlinarith
    · rw [not_lt] at hsρ
      set z : ℂ := (a : ℂ) * (1 + (t : ℂ) * I) with hz
      have hre : z.re = a := by simp [z]
      have hM : ‖mellin (regPart (W.comb j c) (W.comb0 j c)) z‖ ≤ C₁ :=
        hC₁ z (by rw [hre]; exact ha) (by rw [hre]; exact ha2)
      have hFb : ‖W.mellinCont j c z‖ ≤ C₁ + |K₀| / ρ := by
        rw [mellinCont_eq]
        calc _ ≤ ‖mellin (regPart (W.comb j c) (W.comb0 j c)) z‖ + ‖(K₀ : ℂ) / z‖ :=
              norm_add_le _ _
          _ ≤ C₁ + |K₀| / ρ := by
            gcongr
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
            gcongr
      have ha_pow : ‖(a : ℂ) ^ (-q)‖ ≤ ρ⁻¹ ^ N * (2 + |t|) ^ N := by
        rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg ha.le]
        apply zpow_neg_bound ha (by linarith) hρ
        calc ρ ≤ ‖z‖ := hsρ
          _ = a * ‖1 + (t : ℂ) * I‖ := norm_point ha t
          _ ≤ a * (2 + |t|) := by gcongr; linarith [norm_line_le t]
      rw [norm_mul]
      calc ‖(a : ℂ) ^ (-q)‖ * ‖W.mellinCont j c z‖
          ≤ (ρ⁻¹ ^ N * (2 + |t|) ^ N) * (C₁ + |K₀| / ρ) :=
            mul_le_mul ha_pow hFb (norm_nonneg _) (by positivity)
        _ ≤ (2 + (C₁ + |K₀| / ρ) * ρ⁻¹ ^ N) * (2 + |t|) ^ N := by nlinarith

namespace MellinFactor

lemma le_one_add_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · exact le_add_right h
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ 1 + x ^ 2 := le_add_left le_rfl

lemma coe_nnNorm_le {z : ℂ} {b : ℝ} (h : ‖z‖ ≤ b) : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal h

/-- The real bound behind the tail estimate. -/
lemma tail_real {A Kp Cp Ck R t : ℝ} {m N k : ℕ} (hk : k = N + m + 3)
    (hA : A = Cp * (Ck * 2 ^ k) * (1 + Kp)) (hA0 : 0 ≤ A) (hR : 0 ≤ R) (ht : R < |t|) :
    (1 + Kp) * (2 + |t|) ^ m * (Cp * (2 + |t|) ^ N * (Ck * 2 ^ k / (2 + |t|) ^ k)) ≤
      A / (2 + R) * (1 + t ^ 2)⁻¹ := by
  set u : ℝ := 2 + |t| with hu_def
  have hu : 0 < u := by positivity
  have hpow : u ^ k = u ^ m * u ^ N * u ^ 3 := by
    rw [← pow_add, ← pow_add, hk]; congr 1; omega
  have hL : (1 + Kp) * u ^ m * (Cp * u ^ N * (Ck * 2 ^ k / u ^ k)) = A / u ^ 3 := by
    rw [hpow, hA]
    field_simp
  have h1 : 2 + R ≤ u := by rw [hu_def]; linarith
  have h2 : 1 + t ^ 2 ≤ u ^ 2 := by
    rw [hu_def, ← sq_abs t]; nlinarith [abs_nonneg t]
  have h3 : (2 + R) * (1 + t ^ 2) ≤ u ^ 3 :=
    calc (2 + R) * (1 + t ^ 2) ≤ u * u ^ 2 := mul_le_mul h1 h2 (by positivity) hu.le
      _ = u ^ 3 := by ring
  rw [hL]
  calc A / u ^ 3 ≤ A / ((2 + R) * (1 + t ^ 2)) :=
        div_le_div_of_nonneg_left hA0 (by positivity) h3
    _ = A / (2 + R) * (1 + t ^ 2)⁻¹ := by rw [← div_div, div_eq_mul_inv (A / (2 + R))]

end MellinFactor

open MellinFactor in
/-- **Proposition 5.3, the tail.** -/
theorem tailBound : TailBound := by
  intro K C C' N ψ hψm hψ ε hε
  set m : ℕ := ⌈C⌉₊ with hm
  set k : ℕ := N + m + 3 with hk
  obtain ⟨Ck, hCk⟩ := hψ k
  have hCk0 : 0 ≤ Ck := by
    have := hCk 0
    simp only [abs_zero, add_zero, one_pow, div_one] at this
    exact (norm_nonneg _).trans this
  set Kp : ℝ := max K 0 with hKp
  set Cp : ℝ := max C' 0 with hCp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set A : ℝ := Cp * (Ck * 2 ^ k) * (1 + Kp) with hA
  have hA0 : 0 ≤ A := by positivity
  have hI : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) = ENNReal.ofReal π := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Eventually.of_forall fun t => by positivity), integral_univ_inv_one_add_sq]
  refine ⟨max 0 (A * π / ε), fun R hR Ω _ μ hμ Rf M hRf hMm hRf2 hMb => ?_⟩
  have hR0 : 0 ≤ R := le_trans (le_max_left _ _) hR
  have hRA : A * π / ε ≤ R := le_trans (le_max_right _ _) hR
  have hmeas : Measurable (Function.uncurry fun (x : Ω) (t : ℝ) =>
      (‖Rf x t * M t * ψ t‖₊ : ℝ≥0∞)) := by
    have h1 : Measurable fun p : Ω × ℝ => Rf p.1 p.2 * M p.2 * ψ p.2 :=
      (hRf.mul (hMm.comp measurable_snd)).mul (hψm.comp measurable_snd)
    exact h1.nnNorm.coe_nnreal_ennreal
  have hS : MeasurableSet {t : ℝ | R < |t|} := measurableSet_lt measurable_const measurable_abs
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ t in {t : ℝ | R < |t|}, ∫⁻ x, (‖Rf x t * M t * ψ t‖₊ : ℝ≥0∞) ∂μ
      ≤ ∫⁻ t in {t : ℝ | R < |t|},
          ENNReal.ofReal (A / (2 + R)) * ENNReal.ofReal ((1 + t ^ 2)⁻¹) := by
        refine setLIntegral_mono' hS fun t ht => ?_
        have ht' : R < |t| := ht
        have h1 : ∫⁻ x, (‖Rf x t * M t * ψ t‖₊ : ℝ≥0∞) ∂μ =
            (∫⁻ x, (‖Rf x t‖₊ : ℝ≥0∞) ∂μ) * ((‖M t‖₊ : ℝ≥0∞) * ‖ψ t‖₊) := by
          rw [← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
          congr 1
          funext x
          simp only [nnNorm_mul, ENNReal.coe_mul, mul_assoc]
        have h2 : ∫⁻ x, (‖Rf x t‖₊ : ℝ≥0∞) ∂μ ≤ 1 + ENNReal.ofReal (K * (2 + |t|) ^ C) := by
          calc ∫⁻ x, (‖Rf x t‖₊ : ℝ≥0∞) ∂μ ≤ ∫⁻ x, (1 + (‖Rf x t‖₊ : ℝ≥0∞) ^ (2 : ℕ)) ∂μ :=
                lintegral_mono fun x => le_one_add_sq _
            _ = 1 + ∫⁻ x, (‖Rf x t‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ := by
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
            _ ≤ 1 + ENNReal.ofReal (K * (2 + |t|) ^ C) := by gcongr; exact hRf2 t
        have hu1 : (1 : ℝ) ≤ 2 + |t| := by linarith [abs_nonneg t]
        have h3 : (‖M t‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (Cp * (2 + |t|) ^ N) :=
          coe_nnNorm_le ((hMb t).trans (by gcongr; exact le_max_left _ _))
        have h4 : (‖ψ t‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (Ck * 2 ^ k / (2 + |t|) ^ k) := by
          refine coe_nnNorm_le ((hCk t).trans ?_)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc Ck * (2 + |t|) ^ k ≤ Ck * (2 * (1 + |t|)) ^ k := by
                gcongr; linarith [abs_nonneg t]
            _ = Ck * 2 ^ k * (1 + |t|) ^ k := by rw [mul_pow]; ring
        have h5 : 1 + ENNReal.ofReal (K * (2 + |t|) ^ C) ≤
            ENNReal.ofReal ((1 + Kp) * (2 + |t|) ^ m) := by
          have hC : (2 + |t|) ^ C ≤ (2 + |t|) ^ m := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil C)
          have hm1 : (1 : ℝ) ≤ (2 + |t|) ^ m := one_le_pow₀ hu1
          have hKC : K * (2 + |t|) ^ C ≤ Kp * (2 + |t|) ^ m :=
            calc K * (2 + |t|) ^ C ≤ Kp * (2 + |t|) ^ C :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
              _ ≤ Kp * (2 + |t|) ^ m := mul_le_mul_of_nonneg_left hC hKp0
          calc 1 + ENNReal.ofReal (K * (2 + |t|) ^ C)
              ≤ ENNReal.ofReal 1 + ENNReal.ofReal (Kp * (2 + |t|) ^ m) := by
                rw [ENNReal.ofReal_one]
                exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hKC)
            _ = ENNReal.ofReal (1 + Kp * (2 + |t|) ^ m) :=
                (ENNReal.ofReal_add zero_le_one (by positivity)).symm
            _ ≤ ENNReal.ofReal ((1 + Kp) * (2 + |t|) ^ m) := by
                apply ENNReal.ofReal_le_ofReal
                nlinarith
        rw [h1]
        calc (∫⁻ x, (‖Rf x t‖₊ : ℝ≥0∞) ∂μ) * ((‖M t‖₊ : ℝ≥0∞) * ‖ψ t‖₊)
            ≤ ENNReal.ofReal ((1 + Kp) * (2 + |t|) ^ m) *
                (ENNReal.ofReal (Cp * (2 + |t|) ^ N) *
                  ENNReal.ofReal (Ck * 2 ^ k / (2 + |t|) ^ k)) := by
              gcongr
              exact h2.trans h5
          _ = ENNReal.ofReal ((1 + Kp) * (2 + |t|) ^ m *
                (Cp * (2 + |t|) ^ N * (Ck * 2 ^ k / (2 + |t|) ^ k))) := by
              have hX : 0 ≤ (1 + Kp) * (2 + |t|) ^ m := by positivity
              have hY : 0 ≤ Cp * (2 + |t|) ^ N := by positivity
              rw [← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_mul hX]
          _ ≤ ENNReal.ofReal (A / (2 + R) * (1 + t ^ 2)⁻¹) :=
              ENNReal.ofReal_le_ofReal (tail_real hk hA hA0 hR0 ht')
          _ = ENNReal.ofReal (A / (2 + R)) * ENNReal.ofReal ((1 + t ^ 2)⁻¹) :=
              ENNReal.ofReal_mul (by positivity)
    _ ≤ ∫⁻ t, ENNReal.ofReal (A / (2 + R)) * ENNReal.ofReal ((1 + t ^ 2)⁻¹) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (A / (2 + R)) * ENNReal.ofReal π := by
        rw [lintegral_const_mul _ (by fun_prop), hI]
    _ = ENNReal.ofReal (A / (2 + R) * π) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hε] at hRA
        nlinarith

end

end LocalSigns
