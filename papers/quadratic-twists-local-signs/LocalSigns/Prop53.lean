import LocalSigns.Interfaces3c

set_option autoImplicit false

/-!
# Proposition 5.3 (round 3c of stage 3, block Q)

`proposition_5_3 : Proposition_5_1 → Proposition_5_3`. The pairings `∫ Z_k φ_k` of the coordinates
`localZ` converge jointly in distribution, under weights satisfying (4.1), to the pairings
`lapPair (z^{q_k - κ_{j_k}/2} e^{G_{j_k}}) 1 φ_k` of the limit. This holds on every probability
space with white noises and analytic versions `G` of `𝒢_j`. The only hypothesis is
`Proposition_5_1`; the other inputs are results of stages 1–3b that are already proved.

Route (proof of Proposition 5.3 in the manuscript), with `a = 1/T` and
`Y = cutoffY X`:

1. **Truncation** (`TruncationError`): `|∫ (Z - Z^{≤Y}) φ| ≤ ε ∫ |φ|` uniformly in `D` for large `X`
   (`Prop53.trunc_error_bound`).
2. **Transform** (`LapPairFunctionC`; `BilateralTransform` at `z = 1` and on the line `Re z = 1`):
   `∫ Z^{≤Y} φ = ∫_ℝ wt(t) R_j(1+it) dt`, with the weight `wt = a^{-q} 𝓜K(a(1+it)) Λ_φ(1+it)/2π`
   (`Prop53.integral_localZTrunc_eq`). The integrand is integrable (`Prop53.integrable_wt_mul_Rl`).
   This uses the polynomial bound of `MellinFactor`, `TestLaplaceDecay`, and the continuity of the
   weight for `0 < a < 1`, which comes from the strip of `MellinOrder.lean`.
3. **Split at `|t| = N + 1`** (`Prop53.coord_bound`): the coordinate minus its `N`-th
   approximation is the truncation error plus the tail `|t| > N + 1` of the line integral.
   - The tails are small in expectation, uniformly in large `X`, by `TailBound`. Its inputs are the
     second moments of `Proposition_4_3` (through `AuxProbBridge`, `Prop53.lintegral_sq_le`),
     `MellinFactor`, and the decay of `Λ_φ` (`Prop53.psi_decay`). Markov's inequality follows.
   - On `|t| ≤ N + 1`, `Proposition_5_1` applies with `R = N + 1` and the weights `wt`. These
     converge uniformly to `(1+it)^q Λ_φ(1+it)/2π` (`Prop53.tendstoUniformlyOn_wt`).
4. **Limit side.** `Lemma52` (with `NoiseKernelBound`) makes `z^{q-κ/2} e^{G}` almost surely
   `LaplaceAdmissible`. By `LapPairIntegrable`, the truncated line integrals then converge almost
   surely to `lapPair` (`Prop53.tendsto_limit_coord`, with the splice `Prop53.splice`); `tendstoInDistribution_of_ae_tendsto` concludes. Measurability of the limit
   is `Prop53.measurable_limit`.
5. **`ApproxDist`** concludes. The truncation error of step 1 is absorbed into its error
   condition, so `SlutskyVarying` is not needed.

Helper declarations are in the namespace `LocalSigns.Prop53`.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace Prop53

/-- `R_j(1+it) = D_λ(a(1+it)) B_λ(a)`. -/
def Rl (Y : ℕ) (lam ρ : ℕ → ℂ) (a : ℝ) (D : ℤ) (t : ℝ) : ℂ :=
  dirPoly Y lam D ((a : ℂ) * (1 + (t : ℂ) * I)) * dirPoly Y ρ D (a : ℂ)

/-- `a^{-q} 𝓜K(a(1+it))`. -/
def Ml {m : ℕ} (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (a : ℝ) (t : ℝ) :
    ℂ :=
  (a : ℂ) ^ (-q) * W.mellinCont j c ((a : ℂ) * (1 + (t : ℂ) * I))

/-- `Λ_φ(1+it)/2π`. -/
def psi (φ : ℝ → ℝ) (t : ℝ) : ℂ := testLaplace φ (1 + (t : ℂ) * I) / (2 * π)

/-- The weight `a^{-q} 𝓜K(a(1+it)) Λ_φ(1+it)/2π` given to `Proposition_5_1`. -/
def wt {m : ℕ} (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (φ : ℝ → ℝ) (a : ℝ)
    (t : ℝ) : ℂ :=
  (a : ℂ) ^ (-q) * W.mellinCont j c ((a : ℂ) * (1 + (t : ℂ) * I)) *
    testLaplace φ (1 + (t : ℂ) * I) / (2 * π)

/-- Its limit `(1+it)^q Λ_φ(1+it)/2π`. -/
def wt0 (q : ℤ) (φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * I) ^ q * testLaplace φ (1 + (t : ℂ) * I) / (2 * π)

lemma wt_eq {m : ℕ} (W : KernelData m) (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (φ : ℝ → ℝ)
    (a t : ℝ) : wt W j c q φ a t = Ml W j c q a t * psi φ t := by
  simp only [wt, Ml, psi]
  ring

lemma line_ne_zero (t : ℝ) : (1 + (t : ℂ) * I) ≠ 0 := MellinFactor.line_ne_zero t

/-- The continued Mellin transform is continuous along the line `a(1+it)` for `0 < a < 1`
(analyticity on the strip of `MellinOrder.lean`). -/
lemma continuous_mellinCont_line {m : ℕ} {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Continuous (fun t : ℝ => W.mellinCont j c ((a : ℂ) * (1 + (t : ℂ) * I))) := by
  obtain ⟨ε, hε, hok⟩ := MellinOrder.exists_eps hW j
  have hd := (MellinOrder.mellinOK_comb W j hok c).differentiableOn
  set f : ℂ → ℂ := mellin (MellinOrder.regPart (W.comb j c) (W.comb0 j c)) with hf
  set k : ℂ := (W.comb0 j c : ℂ) with hk
  have hcont : ContinuousOn (W.mellinCont j c) (MellinOrder.strip ε ∩ {0}ᶜ) := by
    have heq : W.mellinCont j c = fun s : ℂ => f s + k / s :=
      funext fun s : ℂ => MellinOrder.mellinCont_eq W j c s
    rw [heq]
    exact (hd.continuousOn.mono inter_subset_left).add
      (continuousOn_const.div continuousOn_id fun (s : ℂ) hs => hs.2)
  have hline : Continuous (fun t : ℝ => (a : ℂ) * (1 + (t : ℂ) * I)) := by fun_prop
  have hmem : ∀ t : ℝ, (a : ℂ) * (1 + (t : ℂ) * I) ∈ MellinOrder.strip ε ∩ {0}ᶜ := by
    intro t
    refine ⟨?_, ?_⟩
    · simp only [MellinOrder.strip, Set.mem_ofPred_eq]
      constructor <;> simp <;> linarith
    · intro h
      have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
      simp at this
      linarith
  exact hcont.comp_continuous hline hmem

lemma continuous_Ml {m : ℕ} {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (q : ℤ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Continuous (Ml W j c q a) :=
  continuous_const.mul (continuous_mellinCont_line hW j c ha0 ha1)

lemma continuous_testLaplace_line {φ : ℝ → ℝ} (hφ : IsTest φ) :
    Continuous (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I)) :=
  (testLaplaceEntire φ hφ).continuous.comp (by fun_prop)

lemma continuous_psi {φ : ℝ → ℝ} (hφ : IsTest φ) : Continuous (psi φ) :=
  (continuous_testLaplace_line hφ).div_const _

lemma continuous_wt {m : ℕ} {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (q : ℤ) {φ : ℝ → ℝ} (hφ : IsTest φ) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) : Continuous (wt W j c q φ a) := by
  have h : wt W j c q φ a = fun t : ℝ => Ml W j c q a t * psi φ t :=
    funext fun t : ℝ => wt_eq W j c q φ a t
  rw [h]
  exact (continuous_Ml hW j c q ha0 ha1).mul (continuous_psi hφ)

lemma continuous_wt0 (q : ℤ) {φ : ℝ → ℝ} (hφ : IsTest φ) : Continuous (wt0 q φ) := by
  have h1 : Continuous (fun t : ℝ => (1 + (t : ℂ) * I) ^ q) :=
    (by fun_prop : Continuous (fun t : ℝ => 1 + (t : ℂ) * I)).zpow₀ q
      (fun t : ℝ => Or.inl (line_ne_zero t))
  exact (h1.mul (continuous_testLaplace_line hφ)).div_const _

lemma continuous_dirPoly_line (Y : ℕ) (f : ℕ → ℂ) (D : ℤ) (a : ℝ) :
    Continuous (fun t : ℝ => dirPoly Y f D ((a : ℂ) * (1 + (t : ℂ) * I))) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    exact_mod_cast (by omega : n ≠ 0)
  have hc : Continuous (fun t : ℝ => (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ) * (1 + (t : ℂ) * I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hn0)
  exact continuous_const.div hc fun t : ℝ => Complex.cpow_ne_zero_iff.2 (Or.inl hn0)

lemma continuous_Rl (Y : ℕ) (lam ρ : ℕ → ℂ) (a : ℝ) (D : ℤ) : Continuous (Rl Y lam ρ a D) :=
  (continuous_dirPoly_line Y lam D a).mul continuous_const

/-- `R_j(1+it)` is bounded in `t` (each term has modulus independent of `t`). -/
lemma norm_dirPoly_line_le (Y : ℕ) (f : ℕ → ℂ) (D : ℤ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖dirPoly Y f D ((a : ℂ) * (1 + (t : ℂ) * I))‖ ≤
      ∑ n ∈ Finset.Icc 1 Y, ‖f n * (kronecker D n : ℂ)‖ := by
  unfold dirPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnpos : 0 < n := by omega
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hnpos]
  have hre : ((1 / 2 : ℂ) + (a : ℂ) * (1 + (t : ℂ) * I)).re = 1 / 2 + a := by simp
  rw [hre]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + a) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
  exact div_le_self (norm_nonneg _) h1

lemma norm_Rl_le (Y : ℕ) (lam ρ : ℕ → ℂ) {a : ℝ} (ha : 0 ≤ a) (D : ℤ) (t : ℝ) :
    ‖Rl Y lam ρ a D t‖ ≤
      (∑ n ∈ Finset.Icc 1 Y, ‖lam n * (kronecker D n : ℂ)‖) * ‖dirPoly Y ρ D (a : ℂ)‖ := by
  unfold Rl
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_dirPoly_line_le Y lam D ha t) (norm_nonneg _)

lemma norm_two_pi : ‖(2 * π : ℂ)‖ = 2 * π := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp

lemma one_le_norm_two_pi : (1 : ℝ) ≤ ‖(2 * π : ℂ)‖ := by
  rw [norm_two_pi]
  linarith [Real.pi_gt_three]

/-- Rapid decay of `Λ_φ(1+it)/2π` (`TestLaplaceDecay`, in the form of `LaplacePair.decay`). -/
lemma psi_decay {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∀ k : ℕ, ∃ Ck : ℝ, ∀ t : ℝ, ‖psi φ t‖ ≤ Ck / (1 + |t|) ^ k := by
  intro k
  obtain ⟨B, -, hB⟩ := LaplacePair.exists_tsupport_Iic hφ.2
  obtain ⟨C, hC0, hC⟩ := LaplacePair.decay hφ hB k
  refine ⟨C * Real.exp B, fun t : ℝ => ?_⟩
  have hz : 0 ≤ (1 + (t : ℂ) * I).re := by simp
  have h1 := hC _ hz
  have hre : (1 + (t : ℂ) * I).re = 1 := by simp
  rw [hre, one_mul] at h1
  have hnorm : |t| ≤ ‖(1 + (t : ℂ) * I)‖ := by
    have := Complex.abs_im_le_norm (1 + (t : ℂ) * I)
    simpa using this
  unfold psi
  rw [norm_div]
  calc ‖testLaplace φ (1 + (t : ℂ) * I)‖ / ‖(2 * π : ℂ)‖
      ≤ ‖testLaplace φ (1 + (t : ℂ) * I)‖ := div_le_self (norm_nonneg _) one_le_norm_two_pi
    _ ≤ C * Real.exp B / (1 + ‖(1 + (t : ℂ) * I)‖) ^ k := h1
    _ ≤ C * Real.exp B / (1 + |t|) ^ k := by gcongr

lemma measurable_psi {φ : ℝ → ℝ} (hφ : IsTest φ) : Measurable (psi φ) :=
  (continuous_psi hφ).measurable

/-- `(2+x)^N/(1+x)^{N+2} ≤ 2^N/(1+x²)` for `x ≥ 0`. -/
lemma pow_div_pow_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (2 + x) ^ N / (1 + x) ^ (N + 2) ≤ 2 ^ N * (1 + x ^ 2)⁻¹ := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity), mul_assoc]
  have h3 : (2 + x) ^ N ≤ 2 ^ N * (1 + x) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) N
  have h4 : (1 + x ^ 2)⁻¹ * (1 + x) ^ (N + 2) ≥ (1 + x) ^ N := by
    rw [pow_add, ← mul_assoc, mul_comm ((1 + x ^ 2)⁻¹), mul_assoc]
    have h5 : 1 ≤ (1 + x ^ 2)⁻¹ * (1 + x) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ h2]
      nlinarith
    calc (1 + x) ^ N = (1 + x) ^ N * 1 := (mul_one _).symm
      _ ≤ (1 + x) ^ N * ((1 + x ^ 2)⁻¹ * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  calc (2 + x) ^ N ≤ 2 ^ N * (1 + x) ^ N := h3
    _ ≤ 2 ^ N * ((1 + x ^ 2)⁻¹ * (1 + x) ^ (N + 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The weight is integrable on the line, given the polynomial bound of `MellinFactor`. -/
lemma integrable_wt {m : ℕ} {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (q : ℤ) {φ : ℝ → ℝ} (hφ : IsTest φ) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {C' : ℝ} {N' : ℕ} (hM : ∀ t : ℝ, ‖Ml W j c q a t‖ ≤ C' * (2 + |t|) ^ N') :
    Integrable (wt W j c q φ a) volume := by
  obtain ⟨Ck, hCk⟩ := psi_decay hφ (N' + 2)
  refine ((integrable_inv_one_add_sq).const_mul (|C'| * |Ck| * 2 ^ N')).mono'
    (continuous_wt hW j c q hφ ha0 ha1).aestronglyMeasurable (Eventually.of_forall fun t : ℝ => ?_)
  rw [wt_eq, norm_mul]
  have hx : 0 ≤ |t| := abs_nonneg t
  have hA : ‖Ml W j c q a t‖ ≤ |C'| * (2 + |t|) ^ N' :=
    (hM t).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
  have hB : ‖psi φ t‖ ≤ |Ck| / (1 + |t|) ^ (N' + 2) :=
    (hCk t).trans (div_le_div_of_nonneg_right (le_abs_self Ck) (by positivity))
  have hP := pow_div_pow_le |t| hx N'
  rw [sq_abs] at hP
  calc ‖Ml W j c q a t‖ * ‖psi φ t‖
      ≤ (|C'| * (2 + |t|) ^ N') * (|Ck| / (1 + |t|) ^ (N' + 2)) :=
        mul_le_mul hA hB (norm_nonneg _) (by positivity)
    _ = |C'| * |Ck| * ((2 + |t|) ^ N' / (1 + |t|) ^ (N' + 2)) := by ring
    _ ≤ |C'| * |Ck| * (2 ^ N' * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = |C'| * |Ck| * 2 ^ N' * (1 + t ^ 2)⁻¹ := by ring

lemma integrable_wt_mul_Rl {m : ℕ} {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (q : ℤ) {φ : ℝ → ℝ} (hφ : IsTest φ) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {C' : ℝ} {N' : ℕ} (hM : ∀ t : ℝ, ‖Ml W j c q a t‖ ≤ C' * (2 + |t|) ^ N')
    (Y : ℕ) (lam ρ : ℕ → ℂ) (D : ℤ) :
    Integrable (fun t : ℝ => wt W j c q φ a t * Rl Y lam ρ a D t) volume :=
  (integrable_wt hW j c q hφ ha0 ha1 hM).mul_bdd (continuous_Rl Y lam ρ a D).aestronglyMeasurable
    (Eventually.of_forall fun t : ℝ => norm_Rl_le Y lam ρ ha0.le D t)

/-- **Steps 1–2 per sample.** By `LapPairFunctionC` and `BilateralTransform`, the pairing of the
truncated coordinate is `∫ wt · R_j` on the line `Re z = 1`. -/
lemma integral_localZTrunc_eq {m : ℕ} (A : ArithData m) (W : KernelData m) (hW : W.AnalyticHyp)
    (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ) (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ : IsTest φ) :
    (∫ v : ℝ, localZTrunc A W j c q ρ Y T D v * (φ v : ℂ)) =
      ∫ t : ℝ, wt W j c q φ (1 / T) t * Rl Y (A.lam j) ρ (1 / T) D t := by
  obtain ⟨hmeas, htr⟩ := bilateralTransform m A W hW j c q ρ Y T D hT
  have hint : Integrable (fun v : ℝ => (Real.exp (-v) : ℂ) * localZTrunc A W j c q ρ Y T D v)
      volume := by
    refine (htr 1 (by norm_num)).1.congr (Eventually.of_forall fun v : ℝ => ?_)
    simp only [one_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [lapPairFunctionC _ hmeas.aestronglyMeasurable hint φ hφ]
  unfold lapPair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t : ℝ => ?_)
  have hz : 0 < (((1 : ℝ) : ℂ) + (t : ℂ) * I).re := by simp
  simp only
  rw [(htr _ hz).2]
  simp only [wt, Rl, Complex.ofReal_one]
  ring

/-- `(-(N+1), N+1]ᶜ ⊆ {N < |t|}`. -/
lemma compl_Ioc_subset (N : ℕ) :
    (Ioc (-((N : ℝ) + 1)) ((N : ℝ) + 1))ᶜ ⊆ {t : ℝ | (N : ℝ) < |t|} := by
  intro t ht
  simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at ht
  simp only [mem_ofPred_eq]
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

/-- The tail of a line integral, bounded in `ℝ≥0∞` by the lower integral over `|t| > N`. -/
lemma ofReal_norm_tail_le (f : ℝ → ℂ) (N : ℕ) :
    ENNReal.ofReal ‖∫ t in (Ioc (-((N : ℝ) + 1)) ((N : ℝ) + 1))ᶜ, f t‖ ≤
      ∫⁻ t in {t : ℝ | (N : ℝ) < |t|}, (‖f t‖₊ : ℝ≥0∞) := by
  rw [ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  exact lintegral_mono_set (compl_Ioc_subset N)

/-- Splitting the line at `|t| = N + 1`. -/
lemma integral_eq_interval_add_compl (f : ℝ → ℂ) (hf : Integrable f volume) (N : ℕ) :
    (∫ t : ℝ, f t) = (∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1), f t) +
      ∫ t in (Ioc (-((N : ℝ) + 1)) ((N : ℝ) + 1))ᶜ, f t := by
  rw [intervalIntegral.integral_of_le (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]),
    integral_add_compl measurableSet_Ioc hf]

lemma integrable_abs_test {φ : ℝ → ℝ} (hφ : IsTest φ) : Integrable (fun v : ℝ => |φ v|) volume :=
  (continuous_abs.comp hφ.1.continuous).integrable_of_hasCompactSupport
    (LaplacePair.hasCompactSupport_of_vanish hφ.2 (fun (v : ℝ) (hv : φ v = 0) => by simp [hv]))

/-- **Step 1, the truncation error per sample**: `|∫ (Z - Z^{≤Y}) φ| ≤ ε ∫ |φ|`. -/
lemma trunc_error_bound {m : ℕ} (A : ArithData m) (W : KernelData m) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ) {φ : ℝ → ℝ}
    (hφ : IsTest φ) {d ε₁ : ℝ} (hd : tsupport φ ⊆ Iic d)
    (hZ : Measurable (localZ A W j c q ρ Y T D)) (hZt : Measurable (localZTrunc A W j c q ρ Y T D))
    (htr : ∀ v : ℝ, v ≤ d →
      ‖localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v‖ ≤ ε₁) :
    Integrable (fun v : ℝ => (localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v) *
        (φ v : ℂ)) volume ∧
      ‖∫ v : ℝ, (localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v) * (φ v : ℂ)‖ ≤
        ε₁ * ∫ v : ℝ, |φ v| := by
  have hbound : ∀ v : ℝ,
      ‖(localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v) * (φ v : ℂ)‖ ≤
        ε₁ * |φ v| := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hv : v ≤ d
    · exact mul_le_mul_of_nonneg_right (htr v hv) (abs_nonneg _)
    · have h0 : φ v = 0 := image_eq_zero_of_notMem_tsupport fun (h : v ∈ tsupport φ) => hv (hd h)
      simp [h0]
  have hg := (integrable_abs_test hφ).const_mul ε₁
  have hmeas : AEStronglyMeasurable (fun v : ℝ =>
      (localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v) * (φ v : ℂ)) volume :=
    ((hZ.sub hZt).mul
      (Complex.measurable_ofReal.comp hφ.1.continuous.measurable)).aestronglyMeasurable
  refine ⟨hg.mono' hmeas (Eventually.of_forall hbound), ?_⟩
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  exact integral_const_mul ε₁ _

/-- `Z^{≤Y} φ` is integrable: `e^{-v} Z^{≤Y}` is integrable (`BilateralTransform` at `z = 1`) and
`e^{v} φ` is bounded. -/
lemma integrable_localZTrunc_mul {m : ℕ} (A : ArithData m) (W : KernelData m)
    (hW : W.AnalyticHyp) (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ)
    (D : ℤ) (hT : 0 < T) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    Integrable (fun v : ℝ => localZTrunc A W j c q ρ Y T D v * (φ v : ℂ)) volume := by
  obtain ⟨-, htr⟩ := bilateralTransform m A W hW j c q ρ Y T D hT
  have hint := (htr 1 (by norm_num)).1
  have hcs : HasCompactSupport (LaplaceFunction.expMul φ) :=
    LaplacePair.hasCompactSupport_of_vanish hφ.2
      (fun (v : ℝ) (hv : φ v = 0) => by simp [LaplaceFunction.expMul, hv])
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous (LaplaceFunction.expMul_continuous hφ)
  refine (hint.mul_bdd (LaplaceFunction.expMul_continuous hφ).aestronglyMeasurable
    (Eventually.of_forall hB)).congr (Eventually.of_forall fun v : ℝ => ?_)
  simp only [LaplaceFunction.expMul, one_mul]
  have hexp : Complex.exp (-(v : ℂ)) * Complex.exp (v : ℂ) = 1 := by
    rw [← Complex.exp_add]
    simp
  push_cast
  linear_combination (localZTrunc A W j c q ρ Y T D v * (φ v : ℂ)) * hexp

/-- **Per coordinate**: the coordinate minus its `N`-th approximation is the truncation error plus
the tail `|t| > N + 1` of the line integral. -/
lemma coord_bound {m : ℕ} (A : ArithData m) (W : KernelData m) (hW : W.AnalyticHyp)
    (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ)
    (hT : 1 < T) {C' : ℝ} {N' : ℕ} (hM : ∀ t : ℝ, ‖Ml W j c q (1 / T) t‖ ≤ C' * (2 + |t|) ^ N')
    {φ : ℝ → ℝ} (hφ : IsTest φ) {d ε₁ : ℝ} (hd : tsupport φ ⊆ Iic d)
    (hZ : Measurable (localZ A W j c q ρ Y T D))
    (htr : ∀ v : ℝ, v ≤ d →
      ‖localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v‖ ≤ ε₁)
    (N : ℕ) :
    ENNReal.ofReal ‖(∫ v : ℝ, localZ A W j c q ρ Y T D v * (φ v : ℂ)) -
        ∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1),
          wt W j c q φ (1 / T) t * Rl Y (A.lam j) ρ (1 / T) D t‖ ≤
      ENNReal.ofReal (ε₁ * ∫ v : ℝ, |φ v|) +
        ∫⁻ t in {t : ℝ | (N : ℝ) < |t|},
          (‖Rl Y (A.lam j) ρ (1 / T) D t * Ml W j c q (1 / T) t * psi φ t‖₊ : ℝ≥0∞) := by
  have hT0 : 0 < T := by linarith
  have ha0 : 0 < 1 / T := one_div_pos.2 hT0
  have ha1 : 1 / T < 1 := by rw [div_lt_one hT0]; exact hT
  have hZt := (bilateralTransform m A W hW j c q ρ Y T D hT0).1
  obtain ⟨hΔi, hΔ⟩ := trunc_error_bound A W j c q ρ Y T D hφ hd hZ hZt htr
  have hti := integrable_localZTrunc_mul A W hW j c q ρ Y T D hT0 hφ
  have hli := integrable_wt_mul_Rl hW j c q hφ ha0 ha1 hM Y (A.lam j) ρ D
  have h1 : (∫ v : ℝ, localZ A W j c q ρ Y T D v * (φ v : ℂ)) =
      (∫ v : ℝ, localZTrunc A W j c q ρ Y T D v * (φ v : ℂ)) +
        ∫ v : ℝ, (localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v) * (φ v : ℂ) := by
    rw [← integral_add hti hΔi]
    congr 1
    funext v
    ring
  rw [h1, integral_localZTrunc_eq A W hW j c q ρ Y T D hT0 hφ,
    integral_eq_interval_add_compl _ hli N]
  set E1 : ℂ := ∫ v : ℝ, (localZ A W j c q ρ Y T D v - localZTrunc A W j c q ρ Y T D v) *
    (φ v : ℂ)
  set E2 : ℂ := ∫ t in (Ioc (-((N : ℝ) + 1)) ((N : ℝ) + 1))ᶜ,
    wt W j c q φ (1 / T) t * Rl Y (A.lam j) ρ (1 / T) D t
  set I0 : ℂ := ∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1),
    wt W j c q φ (1 / T) t * Rl Y (A.lam j) ρ (1 / T) D t
  have hdiff : I0 + E2 + E1 - I0 = E1 + E2 := by ring
  rw [hdiff]
  have htail := ofReal_norm_tail_le
    (fun t : ℝ => wt W j c q φ (1 / T) t * Rl Y (A.lam j) ρ (1 / T) D t) N
  have hfun : (fun t : ℝ => (‖wt W j c q φ (1 / T) t * Rl Y (A.lam j) ρ (1 / T) D t‖₊ : ℝ≥0∞)) =
      fun t : ℝ => (‖Rl Y (A.lam j) ρ (1 / T) D t * Ml W j c q (1 / T) t * psi φ t‖₊ : ℝ≥0∞) := by
    funext t
    rw [wt_eq]
    congr 2
    ring
  rw [hfun] at htail
  calc ENNReal.ofReal ‖E1 + E2‖ ≤ ENNReal.ofReal (‖E1‖ + ‖E2‖) :=
        ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ENNReal.ofReal ‖E1‖ + ENNReal.ofReal ‖E2‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hΔ) htail

/-- Second moments under `auxProb`, from the weighted sums of `Proposition_4_3`. -/
lemma lintegral_sq_le {X C₀ : ℝ} {w : ℤ → ℝ} (hw : IsAuxMeasure X C₀ w) (f : ℤ → ℂ) {B : ℝ}
    (h : (∑ D ∈ auxRange X, w D * ‖f D‖ ^ 2) ≤ B) :
    ∫⁻ D : ℤ, (‖f D‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂(auxProb w X) ≤ ENNReal.ofReal B := by
  obtain ⟨hw0, -, hw1, -, -⟩ := hw
  rw [(auxProbBridge X w hw0 hw1).2.1]
  calc ∑ D ∈ auxRange X, ENNReal.ofReal (w D) * (‖f D‖₊ : ℝ≥0∞) ^ (2 : ℕ)
      = ∑ D ∈ auxRange X, ENNReal.ofReal (w D * ‖f D‖ ^ 2) := by
        refine Finset.sum_congr rfl fun (D : ℤ) _ => ?_
        rw [Lemma52.coe_nnnorm_eq_ofReal, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (hw0 D)]
    _ = ENNReal.ofReal (∑ D ∈ auxRange X, w D * ‖f D‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun (D : ℤ) _ => mul_nonneg (hw0 D) (by positivity)).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal h

/-- Markov's inequality on `ℤ`. -/
lemma markov_int (ν : Measure ℤ) (F : ℤ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ν {D : ℤ | ENNReal.ofReal r ≤ F D} ≤ (∫⁻ D : ℤ, F D ∂ν) / ENNReal.ofReal r :=
  meas_ge_le_lintegral_div (measurable_of_countable F).aemeasurable
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top

/-- From the coordinate bounds to the vector: if `‖x‖ ≥ ε` while each coordinate is at most
`e_k + f_k` with `e_k ≤ ε/4`, then `∑ f_k ≥ ε/2`. -/
lemma vec_bound {n : ℕ} (x : Fin n → ℂ) (e : Fin n → ℝ) (f : Fin n → ℝ≥0∞) {ε : ℝ}
    (hε : 0 < ε) (he0 : ∀ k : Fin n, 0 ≤ e k) (he : ∀ k : Fin n, e k ≤ ε / 4)
    (h : ∀ k : Fin n, ENNReal.ofReal ‖x k‖ ≤ ENNReal.ofReal (e k) + f k) (hx : ε ≤ ‖x‖) :
    ENNReal.ofReal (ε / 2) ≤ ∑ k : Fin n, f k := by
  by_contra hlt
  push Not at hlt
  have hS : (∑ k : Fin n, f k) ≠ ⊤ := ne_top_of_lt hlt
  have hfin : ∀ k : Fin n, f k ≠ ⊤ :=
    fun k : Fin n => (ENNReal.sum_ne_top.1 hS) k (Finset.mem_univ k)
  have hS' : (∑ k : Fin n, f k).toReal < ε / 2 := by
    rw [← ENNReal.ofReal_toReal hS] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hlt
  have hlt' : ‖x‖ < ε := by
    rw [pi_norm_lt_iff hε]
    intro k
    have h1 := h k
    rw [← ENNReal.ofReal_toReal (hfin k), ← ENNReal.ofReal_add (he0 k) ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (he0 k) ENNReal.toReal_nonneg)] at h1
    have h2 : (f k).toReal ≤ (∑ k : Fin n, f k).toReal :=
      ENNReal.toReal_mono hS (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k))
    linarith [he k]
  linarith

/-- The weights converge uniformly on `[-R, R]`. -/
lemma tendstoUniformlyOn_wt {m : ℕ} (W : KernelData m) (hW : W.AnalyticHyp) (j : Fin m)
    (c : Fin (W.r j) → ℝ) (q : ℤ) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 1)
    (hM : W.mellinCont j c =ᶠ[𝓝[≠] 0] (fun s : ℂ => s ^ q * g s))
    {φ : ℝ → ℝ} (hφ : IsTest φ) {T : ℝ → ℝ} (hT : Admissible T) (R : ℝ) :
    TendstoUniformlyOn (fun (X : ℝ) (t : ℝ) => wt W j c q φ (1 / T X) t) (wt0 q φ) atTop
      (Icc (-R) R) := by
  have h1 := (mellinFactor m W hW j c q g hg hg0 hM).1 R
  have h2 : TendstoUniformlyOn
      (fun (X : ℝ) (t : ℝ) => ((1 / T X : ℝ) : ℂ) ^ (-q) *
        W.mellinCont j c (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)))
      (fun t : ℝ => (1 + (t : ℂ) * I) ^ q) atTop (Icc (-R) R) :=
    fun (u : Set (ℂ × ℂ)) (hu : u ∈ uniformity ℂ) =>
      (Transform.inv_T_tendsto hT).eventually (h1 u hu)
  have hΛ : Continuous (fun t : ℝ => testLaplace φ (1 + (t : ℂ) * I) / (2 * π)) :=
    ((testLaplaceEntire φ hφ).continuous.comp (by fun_prop)).div_const _
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hΛ.continuousOn).isBounded.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
  intro ε hε
  have hB1 : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [h2 (ε / max B 1) (div_pos hε hB1)] with X hX t ht
  have hb : ‖testLaplace φ (1 + (t : ℂ) * I) / (2 * π)‖ ≤ max B 1 :=
    (hB _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have := hX t ht
  rw [dist_eq_norm] at this ⊢
  simp only [wt, wt0]
  calc ‖(1 + (t : ℂ) * I) ^ q * testLaplace φ (1 + (t : ℂ) * I) / (2 * π) -
        ((1 / T X : ℝ) : ℂ) ^ (-q) * W.mellinCont j c (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
          testLaplace φ (1 + (t : ℂ) * I) / (2 * π)‖
      = ‖((1 + (t : ℂ) * I) ^ q - ((1 / T X : ℝ) : ℂ) ^ (-q) *
          W.mellinCont j c (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I))) *
          (testLaplace φ (1 + (t : ℂ) * I) / (2 * π))‖ := by ring_nf
    _ = ‖(1 + (t : ℂ) * I) ^ q - ((1 / T X : ℝ) : ℂ) ^ (-q) *
          W.mellinCont j c (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I))‖ *
          ‖testLaplace φ (1 + (t : ℂ) * I) / (2 * π)‖ := norm_mul _ _
    _ ≤ ‖(1 + (t : ℂ) * I) ^ q - ((1 / T X : ℝ) : ℂ) ^ (-q) *
          W.mellinCont j c (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I))‖ * max B 1 :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ < ε / max B 1 * max B 1 := mul_lt_mul_of_pos_right this hB1
    _ = ε := div_mul_cancel₀ ε hB1.ne'

/-- The splice of the two sides on the line:
`(1+it)^q Λ/2π · (1+it)^{-κ/2} e^{G} = (1/2π) z^{q-κ/2} e^{G} Λ` at `z = 1 + it`. -/
lemma splice (q : ℤ) (κ : ℝ) (φ : ℝ → ℝ) (Gx : ℂ → ℂ) (t : ℝ) :
    wt0 q φ t * ((1 + (t : ℂ) * I) ^ ((-(κ / 2) : ℝ) : ℂ) * Complex.exp (Gx (1 + (t : ℂ) * I))) =
      (1 / (2 * π) : ℂ) * (((((1 : ℝ) : ℂ) + (t : ℂ) * I) ^ ((((q : ℝ) - κ / 2) : ℝ) : ℂ) *
        Complex.exp (Gx (((1 : ℝ) : ℂ) + (t : ℂ) * I))) *
          testLaplace φ (((1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  have h0 : (1 + (t : ℂ) * I) ≠ 0 := line_ne_zero t
  have hsplit : (1 + (t : ℂ) * I) ^ ((((q : ℝ) - κ / 2) : ℝ) : ℂ) =
      (1 + (t : ℂ) * I) ^ q * (1 + (t : ℂ) * I) ^ ((-(κ / 2) : ℝ) : ℂ) := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ h0]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_one, hsplit]
  simp only [wt0]
  field_simp

/-- **Limit side.** For an admissible `F = z^{q-κ/2} e^{G}`, the truncated integrals of
`Proposition_5_1`'s limit converge to the full pairing `lapPair F 1 φ` (`LapPairIntegrable`). -/
lemma tendsto_limit_coord (q : ℤ) (κ : ℝ) {φ : ℝ → ℝ} (hφ : IsTest φ) (Gx : ℂ → ℂ)
    (hF : LaplaceAdmissible (fun z : ℂ => z ^ ((((q : ℝ) - κ / 2) : ℝ) : ℂ) * Complex.exp (Gx z))) :
    Tendsto (fun N : ℕ => ∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1),
        wt0 q φ t * ((1 + (t : ℂ) * I) ^ ((-(κ / 2) : ℝ) : ℂ) * Complex.exp (Gx (1 + (t : ℂ) * I))))
      atTop (𝓝 (lapPair (fun z : ℂ => z ^ ((((q : ℝ) - κ / 2) : ℝ) : ℂ) *
        Complex.exp (Gx z)) 1 φ)) := by
  have hint := lapPairIntegrable _ hF φ hφ 1 one_pos
  have hb : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun N : ℕ => -((N : ℝ) + 1)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
  have h := (intervalIntegral_tendsto_integral hint ha hb).const_mul (1 / (2 * π) : ℂ)
  refine h.congr fun N : ℕ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun (t : ℝ) _ => ?_
  exact (splice q κ φ Gx t).symm

/-- The limit vector is measurable. -/
lemma measurable_limit (Ω : Type) [MeasurableSpace Ω] (m n : ℕ)
    (G : Fin m → ℂ → Ω → ℂ) (hG : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (js : Fin n → Fin m) (θ : Fin n → ℝ) (φs : Fin n → ℝ → ℝ) (hφ : ∀ k : Fin n, IsTest (φs k)) :
    Measurable (fun (x : Ω) (k : Fin n) =>
      lapPair (fun z : ℂ => z ^ ((θ k : ℝ) : ℂ) * Complex.exp (G (js k) z x)) 1 (φs k)) := by
  refine Measurable.of_eval fun k : Fin n => ?_
  unfold lapPair
  refine Measurable.const_mul ?_ _
  have hline : Measurable (fun p : Ω × ℝ => ((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) :=
    measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul_const I)
  have h2 : Measurable (fun p : Ω × ℝ => G (js k) (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) p.1) :=
    (hG (js k)).comp (measurable_fst.prodMk hline)
  have h4 : Measurable (fun p : Ω × ℝ => testLaplace (φs k) (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
    (testLaplaceEntire (φs k) (hφ k)).continuous.measurable.comp hline
  have hF : StronglyMeasurable (fun p : Ω × ℝ =>
      (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) ^ ((θ k : ℝ) : ℂ) *
        Complex.exp (G (js k) (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I) p.1) *
        testLaplace (φs k) (((1 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
    (((hline.pow_const _).mul (Complex.measurable_exp.comp h2)).mul h4).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

end Prop53

open Prop53 in
/-- **Proposition 5.3**, assuming `Proposition_5_1`. -/
theorem proposition_5_3 (h51 : Proposition_5_1) : Proposition_5_3 := by
  intro m A W hA hW ρ hρ C₀ T w hT hw Ω _ μ _ Wn hWn G hG1 hG2 hG3 n js cs qs gs φs hgs hφs
  -- the deterministic factor: polynomial bound for `a ≤ a₀`
  choose CM NM aM haM hMbd using fun k : Fin n => (mellinFactor m W hW (js k) (cs k) (qs k)
    (gs k) (hgs k).1 (hgs k).2.1 (hgs k).2.2).2
  -- second moments of `R_j` (`Proposition_4_3`)
  choose CP KP XP hP using fun k : Fin n =>
    proposition_4_3 m A hA (js k) (ρ (js k)) (hρ (js k)) C₀
  -- supports of the tests
  choose dk hdk0 hdk using fun k : Fin n => LaplacePair.exists_tsupport_Iic (hφs k).2
  -- truncation
  have hTE := fun k : Fin n =>
    truncationError m A W hA hW (js k) (cs k) (qs k) (ρ (js k)) (hρ (js k))
  -- the large `X`
  have ha : Tendsto (fun X : ℝ => 1 / T X) atTop (𝓝 0) :=
    (Transform.inv_T_tendsto hT).mono_right nhdsWithin_le_nhds
  have hgood : ∀ᶠ X in atTop, 1 < T X ∧ T X ≤ Real.log X / Real.log (Real.log X) ^ 2 ∧
      IsAuxMeasure X C₀ (w X) ∧ ∀ k : Fin n, XP k ≤ X ∧ 1 / T X ≤ aM k := by
    have h1 : ∀ᶠ X in atTop, ∀ k : Fin n, XP k ≤ X ∧ 1 / T X ≤ aM k := by
      rw [eventually_all]
      intro k
      exact (eventually_ge_atTop (XP k)).and
        (((tendsto_order.1 ha).2 (aM k) (haM k)).mono fun (X : ℝ) (hX : 1 / T X < aM k) => hX.le)
    filter_upwards [hT.1.eventually_gt_atTop 1, hT.2, hw, h1] with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- `|t| ≤ N + 1`: `Proposition_5_1`
  have hV : ∀ N : ℕ, TendstoInDistribution
      (fun (X : ℝ) (D : ℤ) (k : Fin n) => ∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1),
        wt W (js k) (cs k) (qs k) (φs k) (1 / T X) t *
          Rl (cutoffY X) (A.lam (js k)) (ρ (js k)) (1 / T X) D t)
      atTop
      (fun (x : Ω) (k : Fin n) => ∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1), wt0 (qs k) (φs k) t *
        ((1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ) *
          Complex.exp (G (js k) (1 + (t : ℂ) * I) x)))
      (fun X : ℝ => auxProb (w X) X) μ := by
    intro N
    have hR : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine (h51 m A hA ρ hρ C₀ T w hT hw).2 Ω μ Wn hWn G hG1 hG2 hG3 ((N : ℝ) + 1) hR n js
      (fun (X : ℝ) (k : Fin n) (t : ℝ) => wt W (js k) (cs k) (qs k) (φs k) (1 / T X) t)
      (fun (k : Fin n) (t : ℝ) => wt0 (qs k) (φs k) t)
      (fun k : Fin n => (continuous_wt0 (qs k) (hφs k)).continuousOn) ?_
      (fun k : Fin n => tendstoUniformlyOn_wt W hW (js k) (cs k) (qs k) (gs k) (hgs k).1
        (hgs k).2.1 (hgs k).2.2 (hφs k) hT _)
    filter_upwards [hgood] with X hX k
    have hT0 : 0 < T X := by linarith [hX.1]
    exact (continuous_wt hW (js k) (cs k) (qs k) (hφs k) (one_div_pos.2 hT0)
      (by rw [div_lt_one hT0]; exact hX.1)).continuousOn
  -- the limit side: almost sure convergence of the truncated line integrals
  have hVL : TendstoInDistribution
      (fun (N : ℕ) (x : Ω) (k : Fin n) => ∫ t in (-((N : ℝ) + 1))..((N : ℝ) + 1),
        wt0 (qs k) (φs k) t * ((1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ) *
          Complex.exp (G (js k) (1 + (t : ℂ) * I) x)))
      atTop
      (fun (x : Ω) (k : Fin n) =>
        lapPair (fun z : ℂ => z ^ ((((qs k : ℝ) - A.κ (js k) / 2) : ℝ) : ℂ) *
          Complex.exp (G (js k) z x)) 1 (φs k))
      (fun _ : ℕ => μ) μ := by
    refine tendstoInDistribution_of_ae_tendsto (fun N : ℕ => (hV N).aemeasurable_limit)
      (measurable_limit Ω m n G hG1 js (fun k : Fin n => (qs k : ℝ) - A.κ (js k) / 2) φs
        hφs).aemeasurable ?_
    have hadm : ∀ k : Fin n, ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ =>
        z ^ ((((qs k : ℝ) - A.κ (js k) / 2) : ℝ) : ℂ) * Complex.exp (G (js k) z x)) := by
      intro k
      exact (lemma52 Ω μ inferInstance m Wn hWn A.isReal (js k) noiseKernel noiseKernelBound.1
        noiseKernelBound.2 (G (js k)) (hG1 (js k)) (hG2 (js k))
        (fun (z : ℂ) (hz : 0 < z.re) => hG3 (js k) z hz) ((qs k : ℝ) - A.κ (js k) / 2)).2
    filter_upwards [ae_all_iff.2 hadm] with x hx
    rw [tendsto_pi_nhds]
    intro k
    exact tendsto_limit_coord (qs k) (A.κ (js k)) (hφs k) (fun z : ℂ => G (js k) z x) (hx k)
  refine approxDist (Fin n → ℂ) (fun _ : ℝ => ℤ) (fun X : ℝ => auxProb (w X) X) Ω μ _ _ _ _
    (fun X : ℝ => (measurable_of_countable _).aemeasurable) hV hVL ?_
  -- the error: truncation and tails
  intro ε hε δ hδ
  set δ' : ℝ := δ * ε / (2 * ((n : ℝ) + 1)) with hδ'
  have hδ'pos : 0 < δ' := by positivity
  choose R₀ hR₀ using fun k : Fin n => tailBound (KP k) (CP k) (CM k) (NM k) (psi (φs k))
    (measurable_psi (hφs k)) (psi_decay (hφs k)) δ' hδ'pos
  refine ⟨⌈∑ k : Fin n, |R₀ k|⌉₊, fun (N : ℕ) (hN : ⌈∑ k : Fin n, |R₀ k|⌉₊ ≤ N) => ?_⟩
  have hRN : ∀ k : Fin n, R₀ k ≤ (N : ℝ) := by
    intro k
    calc R₀ k ≤ |R₀ k| := le_abs_self _
      _ ≤ ∑ k' : Fin n, |R₀ k'| :=
          Finset.single_le_sum (fun (k' : Fin n) _ => abs_nonneg (R₀ k')) (Finset.mem_univ k)
      _ ≤ (⌈∑ k : Fin n, |R₀ k|⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ N := by exact_mod_cast hN
  have hI : ∀ k : Fin n, 0 ≤ ∫ v : ℝ, |φs k v| :=
    fun k : Fin n => integral_nonneg fun v : ℝ => abs_nonneg _
  set ε₁ : Fin n → ℝ := fun k : Fin n => ε / (4 * ((∫ v : ℝ, |φs k v|) + 1)) with hε₁
  have hε₁pos : ∀ k : Fin n, 0 < ε₁ k := fun k : Fin n => by
    have := hI k
    positivity
  have htrunc : ∀ᶠ X in atTop, ∀ k : Fin n, ∀ (D : ℤ) (v : ℝ), v ≤ dk k →
      ‖localZ A W (js k) (cs k) (qs k) (ρ (js k)) (cutoffY X) (T X) D v -
        localZTrunc A W (js k) (cs k) (qs k) (ρ (js k)) (cutoffY X) (T X) D v‖ ≤ ε₁ k := by
    rw [eventually_all]
    intro k
    exact (hTE k).2.2 T (dk k) hT (ε₁ k) (hε₁pos k)
  filter_upwards [hgood, htrunc] with X hX hXt
  obtain ⟨hT1, hTL, hwX, hXk⟩ := hX
  have hT0 : 0 < T X := by linarith
  have ha0 : 0 < 1 / T X := one_div_pos.2 hT0
  have ha1 : 1 / T X < 1 := by rw [div_lt_one hT0]; exact hT1
  have hMl : ∀ k : Fin n, ∀ t : ℝ,
      ‖Ml W (js k) (cs k) (qs k) (1 / T X) t‖ ≤ CM k * (2 + |t|) ^ NM k :=
    fun (k : Fin n) (t : ℝ) => hMbd k (1 / T X) ha0 (hXk k).2 t
  set f : Fin n → ℤ → ℝ≥0∞ := fun (k : Fin n) (D : ℤ) => ∫⁻ t in {t : ℝ | (N : ℝ) < |t|},
    (‖Rl (cutoffY X) (A.lam (js k)) (ρ (js k)) (1 / T X) D t *
      Ml W (js k) (cs k) (qs k) (1 / T X) t * psi (φs k) t‖₊ : ℝ≥0∞)
  have hE : ∀ k : Fin n, ∫⁻ D : ℤ, f k D ∂(auxProb (w X) X) ≤ ENNReal.ofReal δ' := by
    intro k
    exact hR₀ k N (hRN k) ℤ (auxProb (w X) X) inferInstance
      (fun (D : ℤ) (t : ℝ) => Rl (cutoffY X) (A.lam (js k)) (ρ (js k)) (1 / T X) D t)
      (Ml W (js k) (cs k) (qs k) (1 / T X))
      (measurable_from_prod_countable_right fun D : ℤ =>
        (continuous_Rl (cutoffY X) (A.lam (js k)) (ρ (js k)) (1 / T X) D).measurable)
      (continuous_Ml hW (js k) (cs k) (qs k) ha0 ha1).measurable
      (fun t : ℝ => lintegral_sq_le hwX _ (hP k X (hXk k).1 (T X) hT1.le hTL (w X) hwX t))
      (hMl k)
  have hε₁le : ∀ k : Fin n, ε₁ k * (∫ v : ℝ, |φs k v|) ≤ ε / 4 := by
    intro k
    have := hI k
    simp only [hε₁]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc _ ≤ auxProb (w X) X {D : ℤ | ENNReal.ofReal (ε / 2) ≤ ∑ k : Fin n, f k D} := by
        refine measure_mono fun (D : ℤ) hD => ?_
        simp only [Set.mem_ofPred_eq] at hD ⊢
        exact vec_bound _ (fun k : Fin n => ε₁ k * ∫ v : ℝ, |φs k v|) (fun k : Fin n => f k D) hε
          (fun k : Fin n => mul_nonneg (hε₁pos k).le (hI k)) hε₁le
          (fun k : Fin n => coord_bound A W hW (js k) (cs k) (qs k) (ρ (js k)) (cutoffY X) (T X) D
            hT1 (hMl k) (hφs k) (hdk k) ((hTE k).2.1 (cutoffY X) (T X) D hT0)
            (fun (v : ℝ) (hv : v ≤ dk k) => hXt k D v hv) N) hD
    _ ≤ (∫⁻ D : ℤ, ∑ k : Fin n, f k D ∂(auxProb (w X) X)) / ENNReal.ofReal (ε / 2) :=
        markov_int _ _ (by positivity)
    _ = (∑ k : Fin n, ∫⁻ D : ℤ, f k D ∂(auxProb (w X) X)) / ENNReal.ofReal (ε / 2) := by
        rw [lintegral_finsetSum _ fun (k : Fin n) _ => measurable_of_countable _]
    _ ≤ (∑ k : Fin n, ENNReal.ofReal δ') / ENNReal.ofReal (ε / 2) := by
        gcongr with k
        exact hE k
    _ ≤ ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity), hδ']
        have hn : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        calc (n : ℝ) * (δ * ε / (2 * ((n : ℝ) + 1))) =
              δ * (ε / 2) * ((n : ℝ) / ((n : ℝ) + 1)) := by
              field_simp
          _ ≤ δ * (ε / 2) * 1 := mul_le_mul_of_nonneg_left hn (by positivity)
          _ = δ * (ε / 2) := mul_one _

end

end LocalSigns
