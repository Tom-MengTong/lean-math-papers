import LocalSigns.Interfaces4a

set_option autoImplicit false

/-!
# Block D of round 4a: the splitting (6.1) (`Split.lean`)

Round 4a of stage 4, block D. Proves the five targets of the
"Block D" section of `Interfaces4a.lean`, in this order:

* `qKernelDominated : QKernelDominated`. On the ball of radius `Re z / 2` around `z`,
  `|qKernelOn (Ioi b) w u| ≤ e^{-(Re z/2) u} / √b` (`norm_qKernelOn_le`), a function in
  `L²(0, ∞)` (`memLp_exp_neg_mul`).
* `truncatedAdmissible : TruncatedAdmissible`. Almost surely `e^{A}` is admissible (`lemma52`
  with `k = noiseKernelOn (Ioo 0 b)`, whose norm is at most that of `noiseKernel`,
  `noiseKernelBound`), and so is `Q` (`momentToAdmissible`; the second moment is bounded on
  `Re z ≥ η`, see below). `z^θ` is admissible for every real `θ` (`admissible_cpow`), and
  products of admissible functions are admissible, so the exceptional set does not depend
  on `θ`.
* `truncationNoContribution (hva : VersionAdditive) : TruncationNoContribution`, proved
  without `hva` as `Split.truncationNoContribution'`. At each `z`, almost surely
  `Q - Q' = 𝒢(qKernelOn (Ici r) z)` (almost sure linearity, `noiseGval_sub`, and
  `qKernelOn_sub_eq`). `MomentToAdmissible` needs the second moment only pointwise in `z`, so
  `e^{rz}(Q - Q')` is almost surely admissible without constructing a version of the noise on
  `[r, ∞)`. `LapPairSupport` then kills the pairing of `z^θ e^{A}(Q - Q')` with tests supported
  in `(-∞, r)`, and `LapPairLinear` splits it (`trunc_det`).
* `splitPairing (hva : VersionAdditive) : SplitPairing`. The first conjunct is `hva` with
  `k = noiseKernel`, `k₁ = noiseKernelOn (Ioo 0 b)`, `k₂ = qKernelOn (Ioi b)`,
  `k₃ z = qKernelOn (Ioi b) 1` and `G₃` the constant `Q 1`; the kernels agree for `u > 0`,
  `u ≠ b` (`kernel_split_eq`). On the line `Re z = 1`,
  `z^θ e^{G} = e^{-Q(1)}(z^θ e^{A} + z^θ e^{A} Q + z^θ e^{A}(e^{Q} - 1 - Q))` (`split_det`). The
  remainder satisfies `|e^{2bz}(e^q - 1 - q)| ≤ 3 |e^{bz} q|² (1 + |e^q|)`
  (`norm_exp_two_mul_remainder_le`, from `|e^w - 1 - w| ≤ 3|w|²(1 + |e^w|)`, by cases on
  `|w| ≤ 1`), with `e^{bz} Q` (`momentToAdmissible`) and `e^{Q}` (`lemma52` with
  `k = qKernelOn (Ioi b)`) almost surely admissible, so its pairing with tests supported in
  `(-∞, 2b)` vanishes by `LapPairSupport`.
* `qDecay : QDecay`. At `z = n + 1`, `E|Q(z)|² ≤ C e^{-2hn}`, so
  `E ∑_n |Q(n+1)|² < ∞` (`lintegral_tsum`); almost surely the series converges and
  `Q(n+1) → 0`. Only the countably many points `n + 1` are used.

The second moments: `E|𝒢(κ)|² ≤ 2 ‖κ‖²` for `𝒢 = noiseGval` (`lintegral_enorm_sq_noiseGval_le`,
from `AnalyticVersion.lintegral_sq_W`), and for `S ⊆ [d, ∞)`, `c ≤ d`, `Re z ≥ η`,
`|e^{cz} qKernelOn S z u|² ≤ (e^{2ηc}/d) e^{-2ηu}` (`norm_exp_mul_qKernelOn_sq_le`), so
`E|e^{cz} 𝒢(qKernelOn S z)|²` is bounded on `Re z ≥ η` (`lintegral_exp_mul_noiseGval_le`). The
cases used are `c = 0`, `d = b` (`Q`), `c = d = b` (`e^{bz} Q`), `c = d = r` (`e^{rz}(Q - Q')`) and
`c = d = h` (`QDecay`).

All five targets are proved; nothing remains. Helper declarations are in the namespace
`LocalSigns.Split`. Every bound variable in a statement has an explicit type.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace Split

/-! ## Polynomial growth and admissibility -/

lemma one_le_one_add_norm (z : ℂ) : (1 : ℝ) ≤ 1 + ‖z‖ :=
  le_add_of_nonneg_right (norm_nonneg z)

lemma polyGrowth_mul {F G : ℂ → ℂ} {η : ℝ} (hF : HasPolyGrowthOn F η)
    (hG : HasPolyGrowthOn G η) : HasPolyGrowthOn (fun z : ℂ => F z * G z) η := by
  obtain ⟨C₁, N₁, h₁⟩ := hF
  obtain ⟨C₂, N₂, h₂⟩ := hG
  refine ⟨C₁ * C₂, N₁ + N₂, fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖F z‖ * ‖G z‖ ≤ (C₁ * (1 + ‖z‖) ^ N₁) * (C₂ * (1 + ‖z‖) ^ N₂) :=
        mul_le_mul (h₁ z hz) (h₂ z hz) (norm_nonneg _) ((norm_nonneg _).trans (h₁ z hz))
    _ = C₁ * C₂ * ((1 + ‖z‖) ^ N₁ * (1 + ‖z‖) ^ N₂) := by ring

lemma polyGrowth_add {F G : ℂ → ℂ} {η : ℝ} (hF : HasPolyGrowthOn F η)
    (hG : HasPolyGrowthOn G η) : HasPolyGrowthOn (fun z : ℂ => F z + G z) η := by
  obtain ⟨C₁, N₁, h₁⟩ := hF
  obtain ⟨C₂, N₂, h₂⟩ := hG
  refine ⟨max C₁ 0 + max C₂ 0, N₁ + N₂, fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := one_le_one_add_norm z
  have e1 : (1 + ‖z‖) ^ N₁ ≤ (1 + ‖z‖) ^ (N₁ + N₂) :=
    pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
  have e2 : (1 + ‖z‖) ^ N₂ ≤ (1 + ‖z‖) ^ (N₁ + N₂) :=
    pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
  have p1 : 0 ≤ (1 + ‖z‖) ^ N₁ := by positivity
  have p2 : 0 ≤ (1 + ‖z‖) ^ N₂ := by positivity
  have q1 : C₁ * (1 + ‖z‖) ^ N₁ ≤ max C₁ 0 * (1 + ‖z‖) ^ (N₁ + N₂) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) p1).trans
      (mul_le_mul_of_nonneg_left e1 (le_max_right _ _))
  have q2 : C₂ * (1 + ‖z‖) ^ N₂ ≤ max C₂ 0 * (1 + ‖z‖) ^ (N₁ + N₂) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) p2).trans
      (mul_le_mul_of_nonneg_left e2 (le_max_right _ _))
  calc ‖F z + G z‖ ≤ ‖F z‖ + ‖G z‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖z‖) ^ N₁ + C₂ * (1 + ‖z‖) ^ N₂ := add_le_add (h₁ z hz) (h₂ z hz)
    _ ≤ max C₁ 0 * (1 + ‖z‖) ^ (N₁ + N₂) + max C₂ 0 * (1 + ‖z‖) ^ (N₁ + N₂) :=
        add_le_add q1 q2
    _ = (max C₁ 0 + max C₂ 0) * (1 + ‖z‖) ^ (N₁ + N₂) := by ring

lemma polyGrowth_const (c : ℂ) (η : ℝ) : HasPolyGrowthOn (fun _ : ℂ => c) η :=
  ⟨‖c‖, 0, fun (z : ℂ) (_ : η ≤ z.re) => by simp⟩

/-- Growth is inherited from a pointwise bound by a constant multiple. -/
lemma polyGrowth_of_le {F G : ℂ → ℂ} {η : ℝ} (c : ℝ) (hG : HasPolyGrowthOn G η)
    (h : ∀ z : ℂ, η ≤ z.re → ‖F z‖ ≤ c * ‖G z‖) : HasPolyGrowthOn F η := by
  obtain ⟨C, N, hC⟩ := hG
  refine ⟨max c 0 * C, N, fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
  calc ‖F z‖ ≤ c * ‖G z‖ := h z hz
    _ ≤ max c 0 * ‖G z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * (C * (1 + ‖z‖) ^ N) := mul_le_mul_of_nonneg_left (hC z hz) (le_max_right _ _)
    _ = max c 0 * C * (1 + ‖z‖) ^ N := by ring

lemma polyGrowth_congr {F G : ℂ → ℂ} {η : ℝ} (hG : HasPolyGrowthOn G η)
    (h : ∀ z : ℂ, η ≤ z.re → F z = G z) : HasPolyGrowthOn F η :=
  polyGrowth_of_le 1 hG fun (z : ℂ) (hz : η ≤ z.re) => by rw [h z hz, one_mul]

/-- `‖F‖ ≤ 3 ‖H₁‖² (1 + ‖H₂‖)` with `H₁`, `H₂` of polynomial growth. -/
lemma polyGrowth_of_sq_mul {F H₁ H₂ : ℂ → ℂ} {η : ℝ} (h₁ : HasPolyGrowthOn H₁ η)
    (h₂ : HasPolyGrowthOn H₂ η)
    (h : ∀ z : ℂ, η ≤ z.re → ‖F z‖ ≤ 3 * ‖H₁ z‖ ^ (2 : ℕ) * (1 + ‖H₂ z‖)) :
    HasPolyGrowthOn F η := by
  obtain ⟨C₁, N₁, hC₁⟩ := h₁
  obtain ⟨C₂, N₂, hC₂⟩ := h₂
  refine ⟨3 * C₁ ^ (2 : ℕ) * (1 + max C₂ 0), 2 * N₁ + N₂, fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
  have X1 : (1 : ℝ) ≤ 1 + ‖z‖ := one_le_one_add_norm z
  have a1 : ‖H₁ z‖ ^ (2 : ℕ) ≤ (C₁ * (1 + ‖z‖) ^ N₁) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) (hC₁ z hz) 2
  have b1 : ‖H₂ z‖ ≤ max C₂ 0 * (1 + ‖z‖) ^ N₂ :=
    (hC₂ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have b2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ N₂ := one_le_pow₀ X1
  have b3 : 1 + ‖H₂ z‖ ≤ (1 + max C₂ 0) * (1 + ‖z‖) ^ N₂ := by
    have := le_max_right C₂ 0
    nlinarith
  calc ‖F z‖ ≤ 3 * ‖H₁ z‖ ^ (2 : ℕ) * (1 + ‖H₂ z‖) := h z hz
    _ ≤ 3 * (C₁ * (1 + ‖z‖) ^ N₁) ^ (2 : ℕ) * ((1 + max C₂ 0) * (1 + ‖z‖) ^ N₂) := by
        apply mul_le_mul _ b3 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left a1 (by norm_num)
    _ = 3 * C₁ ^ (2 : ℕ) * (1 + max C₂ 0) * (1 + ‖z‖) ^ (2 * N₁ + N₂) := by
        rw [pow_add, pow_mul']
        ring

lemma admissible_mul {F G : ℂ → ℂ} (hF : LaplaceAdmissible F) (hG : LaplaceAdmissible G) :
    LaplaceAdmissible (fun z : ℂ => F z * G z) :=
  ⟨hF.1.mul hG.1, fun (η : ℝ) (hη : 0 < η) => polyGrowth_mul (hF.2 η hη) (hG.2 η hη)⟩

lemma admissible_add {F G : ℂ → ℂ} (hF : LaplaceAdmissible F) (hG : LaplaceAdmissible G) :
    LaplaceAdmissible (fun z : ℂ => F z + G z) :=
  ⟨hF.1.add hG.1, fun (η : ℝ) (hη : 0 < η) => polyGrowth_add (hF.2 η hη) (hG.2 η hη)⟩

lemma admissible_const (c : ℂ) : LaplaceAdmissible (fun _ : ℂ => c) :=
  ⟨differentiableOn_const c, fun (η : ℝ) (_ : 0 < η) => polyGrowth_const c η⟩

lemma admissible_sub {F G : ℂ → ℂ} (hF : LaplaceAdmissible F) (hG : LaplaceAdmissible G) :
    LaplaceAdmissible (fun z : ℂ => F z - G z) := by
  have h := admissible_add hF (admissible_mul (admissible_const (-1)) hG)
  have e : (fun z : ℂ => F z - G z) = fun z : ℂ => F z + (-1) * G z := by
    funext (z : ℂ)
    ring
  rw [e]
  exact h

/-- `|z|^θ ≤ K (1 + |z|)^N` for `|z| ≥ η > 0`. -/
lemma rpow_le_poly (θ η : ℝ) (hη : 0 < η) :
    ∃ (K : ℝ) (N : ℕ), ∀ t : ℝ, η ≤ t → t ^ θ ≤ K * (1 + t) ^ N := by
  by_cases hθ : 0 ≤ θ
  · refine ⟨1, ⌈θ⌉₊, fun (t : ℝ) (ht : η ≤ t) => ?_⟩
    have ht0 : 0 ≤ t := hη.le.trans ht
    calc t ^ θ ≤ (1 + t) ^ θ := Real.rpow_le_rpow ht0 (by linarith) hθ
      _ ≤ (1 + t) ^ ((⌈θ⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil θ)
      _ = 1 * (1 + t) ^ (⌈θ⌉₊ : ℕ) := by rw [Real.rpow_natCast, one_mul]
  · have hθ' : θ < 0 := not_le.mp hθ
    refine ⟨η ^ θ, 0, fun (t : ℝ) (ht : η ≤ t) => ?_⟩
    rw [pow_zero, mul_one]
    exact Real.rpow_le_rpow_of_nonpos hη ht hθ'.le

/-- `z^θ` is admissible for real `θ`. -/
lemma admissible_cpow (θ : ℝ) : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ)) := by
  refine ⟨fun (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.re}) => ?_, fun (η : ℝ) (hη : 0 < η) => ?_⟩
  · exact (differentiableAt_id.cpow_const (mem_slitPlane_iff.2 (Or.inl hz))).differentiableWithinAt
  · obtain ⟨K, N, hK⟩ := rpow_le_poly θ η hη
    refine ⟨K, N, fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
    rw [norm_cpow_real]
    have h1 : η ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    exact hK ‖z‖ h1

/-! ## The kernels -/

lemma measurable_qKernel (z : ℂ) : Measurable (qKernel z) := by
  unfold qKernel
  fun_prop

lemma measurable_qKernelOn (S : Set ℝ) (hS : MeasurableSet S) (z : ℂ) :
    Measurable (qKernelOn S z) :=
  (measurable_qKernel z).indicator hS

lemma differentiable_qKernelOn (S : Set ℝ) (u : ℝ) :
    Differentiable ℂ (fun z : ℂ => qKernelOn S z u) := by
  by_cases hu : u ∈ S
  · have e : (fun z : ℂ => qKernelOn S z u) = fun z : ℂ => qKernel z u :=
      funext fun (z : ℂ) => Set.indicator_of_mem hu _
    rw [e]
    unfold qKernel
    fun_prop
  · have e : (fun z : ℂ => qKernelOn S z u) = fun _ : ℂ => (0 : ℂ) :=
      funext fun (z : ℂ) => Set.indicator_of_notMem hu _
    rw [e]
    exact differentiable_const 0

/-- `|qKernel w u| = e^{-Re w · u} / √u`. -/
lemma norm_qKernel (w : ℂ) (u : ℝ) :
    ‖qKernel w u‖ = Real.exp (-(w.re * u)) / Real.sqrt u := by
  rw [qKernel, norm_div, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg u)]
  congr 2
  simp

/-- On a set `S ⊆ [d, ∞)`, `|qKernelOn S w u| ≤ e^{-a u} / √d` when `a ≤ Re w`. -/
lemma norm_qKernelOn_le (S : Set ℝ) (d : ℝ) (hd : 0 < d) (hSd : S ⊆ Ici d) (a : ℝ) (w : ℂ)
    (ha : a ≤ w.re) (u : ℝ) :
    ‖qKernelOn S w u‖ ≤ (Real.sqrt d)⁻¹ * Real.exp (-a * u) := by
  by_cases hu : u ∈ S
  · have hud : d ≤ u := hSd hu
    have hu0 : 0 < u := hd.trans_le hud
    rw [qKernelOn, Set.indicator_of_mem hu, norm_qKernel]
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
    have hsu : Real.sqrt d ≤ Real.sqrt u := Real.sqrt_le_sqrt hud
    have he : Real.exp (-(w.re * u)) ≤ Real.exp (-a * u) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul (inv_anti₀ hsd hsu) he (Real.exp_pos _).le (inv_nonneg.2 hsd.le)
  · rw [qKernelOn, Set.indicator_of_notMem hu, norm_zero]
    positivity

/-- `C e^{-a u} ∈ L²(0, ∞)` for `a > 0`. -/
lemma memLp_exp_neg_mul (a : ℝ) (ha : 0 < a) (C : ℝ) :
    MemLp (fun u : ℝ => C * Real.exp (-a * u)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => C * Real.exp (-a * u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [memLp_two_iff_integrable_sq hmeas]
  have h : IntegrableOn (fun u : ℝ => C ^ (2 : ℕ) * Real.exp (-(2 * a) * u)) (Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 2 * a)).const_mul (C ^ (2 : ℕ))
  refine h.congr_fun (fun (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) => ?_) measurableSet_Ioi
  rw [mul_pow, sq (Real.exp (-a * u)), ← Real.exp_add]
  ring_nf

/-- `qKernelOn S z ∈ L²(0, ∞)` for `S ⊆ [d, ∞)`, `d > 0`, `Re z > 0`. -/
lemma memLp_qKernelOn (S : Set ℝ) (hS : MeasurableSet S) (d : ℝ) (hd : 0 < d) (hSd : S ⊆ Ici d)
    (z : ℂ) (hz : 0 < z.re) : MemLp (qKernelOn S z) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  AnalyticVersion.memLp_of_le_dom (measurable_qKernelOn S hS z)
    (memLp_exp_neg_mul z.re hz (Real.sqrt d)⁻¹)
    fun (u : ℝ) (_ : 0 < u) => norm_qKernelOn_le S d hd hSd z.re z le_rfl u

/-! ## Second moments of white-noise integrals -/

lemma enorm_sq_ofReal_add_I_mul (p q : ℝ) :
    ‖(p : ℂ) + I * (q : ℂ)‖ₑ ^ (2 : ℕ) = ‖p‖ₑ ^ (2 : ℕ) + ‖q‖ₑ ^ (2 : ℕ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [Complex.sq_norm, mul_comm I, Complex.normSq_add_mul_I, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

lemma enorm_sq_div_sqrt_two_le (a b : ℂ) :
    ‖(a + I * b) / (Real.sqrt 2 : ℂ)‖ₑ ^ (2 : ℕ) ≤ ‖a‖ₑ ^ (2 : ℕ) + ‖b‖ₑ ^ (2 : ℕ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : ‖a + I * b‖ ≤ ‖a‖ + ‖b‖ := by
    calc ‖a + I * b‖ ≤ ‖a‖ + ‖I * b‖ := norm_add_le _ _
      _ = ‖a‖ + ‖b‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have h2 : ‖a + I * b‖ ^ (2 : ℕ) ≤ (‖a‖ + ‖b‖) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- `E|W(κ)|² = ‖κ‖²` for one complex white-noise integral. -/
lemma lintegral_enorm_sq_cW {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {W : Fin K → (ℝ → ℝ) → Ω → ℝ} (hW : IsWhiteNoise μ K W)
    (a : Fin K) (κ : ℝ → ℂ) (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ x : Ω, ‖cW W a κ x‖ₑ ^ (2 : ℕ) ∂μ = ∫⁻ u in Ioi (0 : ℝ), ‖κ u‖ₑ ^ (2 : ℕ) := by
  have e1 : ∀ x : Ω, ‖cW W a κ x‖ₑ ^ (2 : ℕ) =
      ‖W a (fun u : ℝ => (κ u).re) x‖ₑ ^ (2 : ℕ) + ‖W a (fun u : ℝ => (κ u).im) x‖ₑ ^ (2 : ℕ) :=
    fun x : Ω => enorm_sq_ofReal_add_I_mul _ _
  have e2 : ∀ u : ℝ, ‖κ u‖ₑ ^ (2 : ℕ) = ‖(κ u).re‖ₑ ^ (2 : ℕ) + ‖(κ u).im‖ₑ ^ (2 : ℕ) := by
    intro (u : ℝ)
    rw [← enorm_sq_ofReal_add_I_mul, mul_comm I, Complex.re_add_im]
  have hre : MemLp (fun u : ℝ => (κ u).re) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.re
  have him : MemLp (fun u : ℝ => (κ u).im) 2 (volume.restrict (Ioi (0 : ℝ))) := hκ.im
  have hm : AEMeasurable (fun u : ℝ => ‖(κ u).re‖ₑ ^ (2 : ℕ)) (volume.restrict (Ioi (0 : ℝ))) :=
    hre.aestronglyMeasurable.eNorm.pow_const 2
  simp_rw [e1, e2]
  rw [lintegral_add_left ((hW.meas a _).eNorm.pow_const 2), lintegral_add_left' hm,
    AnalyticVersion.lintegral_sq_W hW a hre, AnalyticVersion.lintegral_sq_W hW a him]

/-- `E|𝒢(κ)|² ≤ 2 ‖κ‖²` for the normalized white-noise integral `noiseGval`. -/
lemma lintegral_enorm_sq_noiseGval_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ)
    (hκ : MemLp κ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ x : Ω, ‖noiseGval isReal W j κ x‖ₑ ^ (2 : ℕ) ∂μ ≤
      2 * ∫⁻ u in Ioi (0 : ℝ), ‖κ u‖ₑ ^ (2 : ℕ) := by
  have j0 : 2 * (j : ℕ) < 2 * m := by omega
  have j1 : 2 * (j : ℕ) + 1 < 2 * m := by omega
  by_cases hj : isReal j
  · have e : ∀ x : Ω, noiseGval isReal W j κ x = cW W ⟨2 * j, j0⟩ κ x := fun x : Ω => by
      rw [noiseGval, ite_eq_left hj]
    simp_rw [e]
    rw [lintegral_enorm_sq_cW hW _ κ hκ]
    exact le_mul_of_one_le_left zero_le one_le_two
  · have e : ∀ x : Ω, ‖noiseGval isReal W j κ x‖ₑ ^ (2 : ℕ) ≤
        ‖cW W ⟨2 * j, j0⟩ κ x‖ₑ ^ (2 : ℕ) + ‖cW W ⟨2 * j + 1, j1⟩ κ x‖ₑ ^ (2 : ℕ) :=
      fun x : Ω => by
        rw [noiseGval, ite_eq_right hj]
        exact enorm_sq_div_sqrt_two_le _ _
    calc ∫⁻ x : Ω, ‖noiseGval isReal W j κ x‖ₑ ^ (2 : ℕ) ∂μ
        ≤ ∫⁻ x : Ω, (‖cW W ⟨2 * j, j0⟩ κ x‖ₑ ^ (2 : ℕ) +
            ‖cW W ⟨2 * j + 1, j1⟩ κ x‖ₑ ^ (2 : ℕ)) ∂μ := lintegral_mono e
      _ = ∫⁻ x : Ω, ‖cW W ⟨2 * j, j0⟩ κ x‖ₑ ^ (2 : ℕ) ∂μ +
            ∫⁻ x : Ω, ‖cW W ⟨2 * j + 1, j1⟩ κ x‖ₑ ^ (2 : ℕ) ∂μ :=
          lintegral_add_left ((AnalyticVersion.measurable_cW hW _ κ).eNorm.pow_const 2) _
      _ = 2 * ∫⁻ u in Ioi (0 : ℝ), ‖κ u‖ₑ ^ (2 : ℕ) := by
          rw [lintegral_enorm_sq_cW hW _ κ hκ, lintegral_enorm_sq_cW hW _ κ hκ, two_mul]

lemma measurable_noiseGval {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ} (hW : IsWhiteNoise μ (2 * m) W)
    (isReal : Fin m → Prop) (j : Fin m) (κ : ℝ → ℂ) : Measurable (noiseGval isReal W j κ) := by
  have j0 : 2 * (j : ℕ) < 2 * m := by omega
  have j1 : 2 * (j : ℕ) + 1 < 2 * m := by omega
  by_cases hj : isReal j
  · have e : noiseGval isReal W j κ = cW W ⟨2 * j, j0⟩ κ := funext fun x : Ω => by
      rw [noiseGval, ite_eq_left hj]
    rw [e]
    exact AnalyticVersion.measurable_cW hW _ κ
  · have e : noiseGval isReal W j κ = fun x : Ω =>
        (cW W ⟨2 * j, j0⟩ κ x + I * cW W ⟨2 * j + 1, j1⟩ κ x) / (Real.sqrt 2 : ℂ) :=
      funext fun x : Ω => by rw [noiseGval, ite_eq_right hj]
    rw [e]
    exact ((AnalyticVersion.measurable_cW hW _ κ).add
      (measurable_const.mul (AnalyticVersion.measurable_cW hW _ κ))).div_const _

/-- Almost sure linearity of `noiseGval` (difference of two kernels). -/
lemma noiseGval_sub {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ} (hW : IsWhiteNoise μ (2 * m) W)
    (isReal : Fin m → Prop) (j : Fin m) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    noiseGval isReal W j (fun u : ℝ => f u - g u) =ᵐ[μ]
      fun x : Ω => noiseGval isReal W j f x - noiseGval isReal W j g x := by
  have j0 : 2 * (j : ℕ) < 2 * m := by omega
  have j1 : 2 * (j : ℕ) + 1 < 2 * m := by omega
  have h0 := AnalyticVersion.cW_sub (AnalyticVersion.linNoise_of_isWhiteNoise hW ⟨2 * j, j0⟩) hf hg
  by_cases hj : isReal j
  · filter_upwards [h0] with (x : Ω) hx
    rw [noiseGval, ite_eq_left hj, noiseGval, ite_eq_left hj, noiseGval, ite_eq_left hj]
    exact hx
  · have h1 := AnalyticVersion.cW_sub
      (AnalyticVersion.linNoise_of_isWhiteNoise hW ⟨2 * j + 1, j1⟩) hf hg
    filter_upwards [h0, h1] with (x : Ω) hx0 hx1
    rw [noiseGval, ite_eq_right hj, noiseGval, ite_eq_right hj, noiseGval, ite_eq_right hj]
    rw [hx0, hx1]
    ring

/-- `|e^{cz} qKernelOn S z u|² ≤ (e^{2ηc}/d) e^{-2ηu}` for `S ⊆ [d, ∞)`, `c ≤ d`, `Re z ≥ η`. -/
lemma norm_exp_mul_qKernelOn_sq_le (S : Set ℝ) (c d : ℝ) (hcd : c ≤ d) (hd : 0 < d)
    (hSd : S ⊆ Ici d) (η : ℝ) (z : ℂ) (hz : η ≤ z.re) (u : ℝ) :
    ‖Complex.exp ((c : ℂ) * z) * qKernelOn S z u‖ ^ (2 : ℕ) ≤
      Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u) := by
  by_cases hu : u ∈ S
  · have hud : d ≤ u := hSd hu
    have hu0 : 0 < u := hd.trans_le hud
    rw [qKernelOn, Set.indicator_of_mem hu, norm_mul, norm_qKernel, Complex.norm_exp]
    have hre : ((c : ℂ) * z).re = c * z.re := by simp
    rw [hre, mul_pow, div_pow, Real.sq_sqrt hu0.le, sq (Real.exp (c * z.re)),
      sq (Real.exp (-(z.re * u))), ← Real.exp_add, ← Real.exp_add]
    have h1 : Real.exp (c * z.re + c * z.re) * Real.exp (-(z.re * u) + -(z.re * u)) ≤
        Real.exp (2 * η * c) * Real.exp (-(2 * η) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 (hcd.trans hud))]
    calc Real.exp (c * z.re + c * z.re) * (Real.exp (-(z.re * u) + -(z.re * u)) / u)
        = Real.exp (c * z.re + c * z.re) * Real.exp (-(z.re * u) + -(z.re * u)) / u := by ring
      _ ≤ Real.exp (2 * η * c) * Real.exp (-(2 * η) * u) / u := by gcongr
      _ ≤ Real.exp (2 * η * c) * Real.exp (-(2 * η) * u) / d := by gcongr
      _ = Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u) := by ring
  · rw [qKernelOn, Set.indicator_of_notMem hu, mul_zero, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity

/-- The second moment of `e^{cz}` times the noise integral of `qKernelOn S z`, `S ⊆ [d, ∞)`,
`c ≤ d`, is bounded on `Re z ≥ η`, uniformly in `z`. -/
lemma lintegral_exp_mul_noiseGval_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) (S : Set ℝ)
    (hS : MeasurableSet S) (c d : ℝ) (hcd : c ≤ d) (hd : 0 < d) (hSd : S ⊆ Ici d) (η : ℝ)
    (hη : 0 < η) (z : ℂ) (hz : η ≤ z.re) :
    ∫⁻ x : Ω, ‖Complex.exp ((c : ℂ) * z) * noiseGval isReal W j (qKernelOn S z) x‖ₑ ^ (2 : ℕ) ∂μ ≤
      ENNReal.ofReal (2 * ∫ u in Ioi (0 : ℝ),
        Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u)) := by
  have hz0 : 0 < z.re := hη.trans_le hz
  have hκ := memLp_qKernelOn S hS d hd hSd z hz0
  have hint : Integrable (fun u : ℝ => Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 2 * η)).const_mul _
  have hne : ‖Complex.exp ((c : ℂ) * z)‖ₑ ^ (2 : ℕ) ≠ ⊤ := ENNReal.pow_ne_top eNorm_ne_top
  have e1 : ∀ x : Ω,
      ‖Complex.exp ((c : ℂ) * z) * noiseGval isReal W j (qKernelOn S z) x‖ₑ ^ (2 : ℕ) =
        ‖Complex.exp ((c : ℂ) * z)‖ₑ ^ (2 : ℕ) *
          ‖noiseGval isReal W j (qKernelOn S z) x‖ₑ ^ (2 : ℕ) := by
    intro (x : Ω)
    rw [eNorm_mul, mul_pow]
  have e2 : ∀ u : ℝ, ‖Complex.exp ((c : ℂ) * z)‖ₑ ^ (2 : ℕ) * ‖qKernelOn S z u‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal (Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u)) := by
    intro (u : ℝ)
    rw [← mul_pow, ← eNorm_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_exp_mul_qKernelOn_sq_le S c d hcd hd hSd η z hz u)
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ hne]
  calc ‖Complex.exp ((c : ℂ) * z)‖ₑ ^ (2 : ℕ) *
        ∫⁻ x : Ω, ‖noiseGval isReal W j (qKernelOn S z) x‖ₑ ^ (2 : ℕ) ∂μ
      ≤ ‖Complex.exp ((c : ℂ) * z)‖ₑ ^ (2 : ℕ) *
          (2 * ∫⁻ u in Ioi (0 : ℝ), ‖qKernelOn S z u‖ₑ ^ (2 : ℕ)) := by
        gcongr
        exact lintegral_enorm_sq_noiseGval_le hW isReal j _ hκ
    _ = 2 * ∫⁻ u in Ioi (0 : ℝ),
          ‖Complex.exp ((c : ℂ) * z)‖ₑ ^ (2 : ℕ) * ‖qKernelOn S z u‖ₑ ^ (2 : ℕ) := by
        rw [lintegral_const_mul' _ _ hne]
        ring
    _ ≤ 2 * ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u)) := by
        gcongr with u
        exact e2 u
    _ = ENNReal.ofReal (2 * ∫ u in Ioi (0 : ℝ),
          Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun (u : ℝ) => by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-! ## Almost sure admissibility -/

lemma integral_norm_sq_indicator_le (S : Set ℝ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ u in Ioi (0 : ℝ), ‖S.indicator f u‖ ^ (2 : ℕ) ≤ ∫ u in Ioi (0 : ℝ), ‖f u‖ ^ (2 : ℕ) :=
  integral_mono_of_nonneg (Eventually.of_forall fun (_ : ℝ) => pow_nonneg (norm_nonneg _) 2)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (Eventually.of_forall fun (u : ℝ) =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self f u) 2)

/-- Almost surely `e^{A}` is admissible (`lemma52` with the kernel truncated to `(0, b)`). -/
lemma ae_admissible_exp_A {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : IsProbabilityMeasure μ) {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) (b : ℝ)
    (A : ℂ → Ω → ℂ) (hAm : Measurable (fun p : Ω × ℂ => A p.2 p.1))
    (hAd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => A z x) {z : ℂ | 0 < z.re})
    (hAv : ∀ z : ℂ, 0 < z.re → A z =ᵐ[μ] noiseGval isReal W j (noiseKernelOn (Ioo 0 b) z)) :
    ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => Complex.exp (A z x)) := by
  have hk : ∀ z : ℂ, 0 < z.re →
      MemLp (noiseKernelOn (Ioo 0 b) z) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun (z : ℂ) (hz : 0 < z.re) =>
      (noiseKernelBound.1 z hz).indicator measurableSet_Ioo.nullMeasurableSet
  have hkb : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ z : ℂ, η ≤ z.re →
      (∫ u in Ioi (0 : ℝ), ‖noiseKernelOn (Ioo 0 b) z u‖ ^ (2 : ℕ)) ≤
        C * (1 + Real.log (2 + ‖z‖)) := by
    intro (η : ℝ) (hη : 0 < η)
    obtain ⟨C, hC⟩ := noiseKernelBound.2 η hη
    exact ⟨C, fun (z : ℂ) (hz : η ≤ z.re) =>
      (integral_norm_sq_indicator_le (Ioo 0 b) (noiseKernel z)
        (noiseKernelBound.1 z (hη.trans_le hz))).trans (hC z hz)⟩
  have h := (lemma52 Ω μ hμ m W hW isReal j (noiseKernelOn (Ioo 0 b)) hk hkb A hAm hAd hAv 0).2
  filter_upwards [h] with (x : Ω) hx
  have e : (fun z : ℂ => Complex.exp (A z x)) =
      fun z : ℂ => z ^ ((0 : ℝ) : ℂ) * Complex.exp (A z x) := by
    funext (z : ℂ)
    simp
  rw [e]
  exact hx

/-- Almost surely `e^{cz} Y` is admissible, for a version `Y` of the noise integral of
`qKernelOn S`, `S ⊆ [d, ∞)`, `c ≤ d`: its second moment is bounded on `Re z ≥ η`
(`lintegral_exp_mul_noiseGval_le`), then `momentToAdmissible`. -/
lemma ae_admissible_exp_mul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : IsProbabilityMeasure μ) {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) (S : Set ℝ)
    (hS : MeasurableSet S) (c d : ℝ) (hcd : c ≤ d) (hd : 0 < d) (hSd : S ⊆ Ici d)
    (Y : ℂ → Ω → ℂ) (hYm : Measurable (fun p : Ω × ℂ => Y p.2 p.1))
    (hYd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Y z x) {z : ℂ | 0 < z.re})
    (hYv : ∀ z : ℂ, 0 < z.re → Y z =ᵐ[μ] noiseGval isReal W j (qKernelOn S z)) :
    ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => Complex.exp ((c : ℂ) * z) * Y z x) := by
  have hFm : Measurable (fun p : Ω × ℂ => Complex.exp ((c : ℂ) * p.2) * Y p.2 p.1) :=
    (Complex.measurable_exp.comp (measurable_const.mul measurable_snd)).mul hYm
  refine momentToAdmissible Ω μ hμ (fun (z : ℂ) (x : Ω) => Complex.exp ((c : ℂ) * z) * Y z x)
    hFm ?_ ?_
  · filter_upwards [hYd] with (x : Ω) hx
    exact ((differentiable_id.const_mul (c : ℂ)).cexp.differentiableOn).mul hx
  · intro (η : ℝ) (hη : 0 < η)
    refine ⟨2 * ∫ u in Ioi (0 : ℝ), Real.exp (2 * η * c) / d * Real.exp (-(2 * η) * u), 0,
      fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
    rw [pow_zero, mul_one]
    have hz0 : 0 < z.re := hη.trans_le hz
    calc ∫⁻ (x : Ω), (‖Complex.exp ((c : ℂ) * z) * Y z x‖₊ : ℝ≥0∞) ^ (2 : ℕ) ∂μ
        = ∫⁻ (x : Ω), ‖Complex.exp ((c : ℂ) * z) *
            noiseGval isReal W j (qKernelOn S z) x‖ₑ ^ (2 : ℕ) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hYv z hz0] with (x : Ω) hx
          rw [hx]
          rfl
      _ ≤ _ := lintegral_exp_mul_noiseGval_le hW isReal j S hS c d hcd hd hSd η hη z hz

/-- Almost surely a version `Q` of the noise integral of `qKernelOn S`, `S ⊆ (b, ∞)`, is
admissible (the case `c = 0` of `ae_admissible_exp_mul`). -/
lemma ae_admissible_Q {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : IsProbabilityMeasure μ) {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) (S : Set ℝ)
    (hS : MeasurableSet S) (b : ℝ) (hb : 0 < b) (hSb : S ⊆ Ioi b)
    (Q : ℂ → Ω → ℂ) (hQm : Measurable (fun p : Ω × ℂ => Q p.2 p.1))
    (hQd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Q z x) {z : ℂ | 0 < z.re})
    (hQv : ∀ z : ℂ, 0 < z.re → Q z =ᵐ[μ] noiseGval isReal W j (qKernelOn S z)) :
    ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => Q z x) := by
  have h := ae_admissible_exp_mul hμ hW isReal j S hS 0 b hb.le hb
    (hSb.trans Ioi_subset_Ici_self) Q hQm hQd hQv
  filter_upwards [h] with (x : Ω) hx
  have e : (fun z : ℂ => Q z x) = fun z : ℂ => Complex.exp (((0 : ℝ) : ℂ) * z) * Q z x := by
    funext (z : ℂ)
    simp
  rw [e]
  exact hx

/-- Almost surely `e^{Q}` is admissible (`lemma52` with the kernel `qKernelOn S`, whose norm is
bounded on `Re z ≥ η`). -/
lemma ae_admissible_exp_Q {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : IsProbabilityMeasure μ) {m : ℕ} {W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise μ (2 * m) W) (isReal : Fin m → Prop) (j : Fin m) (S : Set ℝ)
    (hS : MeasurableSet S) (d : ℝ) (hd : 0 < d) (hSd : S ⊆ Ici d)
    (Q : ℂ → Ω → ℂ) (hQm : Measurable (fun p : Ω × ℂ => Q p.2 p.1))
    (hQd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => Q z x) {z : ℂ | 0 < z.re})
    (hQv : ∀ z : ℂ, 0 < z.re → Q z =ᵐ[μ] noiseGval isReal W j (qKernelOn S z)) :
    ∀ᵐ x ∂μ, LaplaceAdmissible (fun z : ℂ => Complex.exp (Q z x)) := by
  have hk : ∀ z : ℂ, 0 < z.re → MemLp (qKernelOn S z) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun (z : ℂ) (hz : 0 < z.re) => memLp_qKernelOn S hS d hd hSd z hz
  have hkb : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ z : ℂ, η ≤ z.re →
      (∫ u in Ioi (0 : ℝ), ‖qKernelOn S z u‖ ^ (2 : ℕ)) ≤ C * (1 + Real.log (2 + ‖z‖)) := by
    intro (η : ℝ) (hη : 0 < η)
    have hint : Integrable (fun u : ℝ => Real.exp (2 * η * 0) / d * Real.exp (-(2 * η) * u))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 2 * η)).const_mul _
    have hI₀ : 0 ≤ ∫ u in Ioi (0 : ℝ), Real.exp (2 * η * 0) / d * Real.exp (-(2 * η) * u) :=
      integral_nonneg fun (u : ℝ) => by positivity
    refine ⟨∫ u in Ioi (0 : ℝ), Real.exp (2 * η * 0) / d * Real.exp (-(2 * η) * u),
      fun (z : ℂ) (hz : η ≤ z.re) => ?_⟩
    have h1 : (∫ u in Ioi (0 : ℝ), ‖qKernelOn S z u‖ ^ (2 : ℕ)) ≤
        ∫ u in Ioi (0 : ℝ), Real.exp (2 * η * 0) / d * Real.exp (-(2 * η) * u) := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun (_ : ℝ) => pow_nonneg (norm_nonneg _) 2) hint
        (Eventually.of_forall fun (u : ℝ) => ?_)
      have := norm_exp_mul_qKernelOn_sq_le S 0 d hd.le hd hSd η z hz u
      simpa using this
    have h2 : (1 : ℝ) ≤ 1 + Real.log (2 + ‖z‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg z] : (1 : ℝ) ≤ 2 + ‖z‖)
      linarith
    exact h1.trans (le_mul_of_one_le_right hI₀ h2)
  have h := (lemma52 Ω μ hμ m W hW isReal j (qKernelOn S) hk hkb Q hQm hQd hQv 0).2
  filter_upwards [h] with (x : Ω) hx
  have e : (fun z : ℂ => Complex.exp (Q z x)) =
      fun z : ℂ => z ^ ((0 : ℝ) : ℂ) * Complex.exp (Q z x) := by
    funext (z : ℂ)
    simp
  rw [e]
  exact hx

/-! ## Deterministic steps -/

/-- The pairing only sees the values on the line `Re z = η`. -/
lemma lapPair_congr_line {F F' : ℂ → ℂ} (η : ℝ) (φ : ℝ → ℝ)
    (h : ∀ t : ℝ, F ((η : ℂ) + (t : ℂ) * I) = F' ((η : ℂ) + (t : ℂ) * I)) :
    lapPair F η φ = lapPair F' η φ := by
  unfold lapPair
  congr 2
  funext (t : ℝ)
  rw [h t]

lemma lapPair_const_mul (c : ℂ) (F : ℂ → ℂ) (η : ℝ) (φ : ℝ → ℝ) :
    lapPair (fun z : ℂ => c * F z) η φ = c * lapPair F η φ := by
  unfold lapPair
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

lemma lapPair_add {F G : ℂ → ℂ} (hF : LaplaceAdmissible F) (hG : LaplaceAdmissible G)
    {φ : ℝ → ℝ} (hφ : IsTest φ) :
    lapPair (fun z : ℂ => F z + G z) 1 φ = lapPair F 1 φ + lapPair G 1 φ := by
  have h := (lapPairLinear_holds F G hF hG φ φ hφ hφ 1 one_pos 1 0).1
  simp only [one_mul] at h
  exact h

/-- `|e^w - 1 - w| ≤ 3 |w|² (1 + |e^w|)`. -/
lemma norm_exp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ (2 : ℕ) * (1 + ‖Complex.exp w‖) := by
  have hE : 0 ≤ ‖Complex.exp w‖ := norm_nonneg _
  have h2 : 0 ≤ ‖w‖ ^ (2 : ℕ) := by positivity
  by_cases hw : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le hw
    nlinarith [mul_nonneg h2 hE]
  · replace hw : 1 < ‖w‖ := not_le.mp hw
    have h1 : ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w‖ + 1 + ‖w‖ := by
      calc ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w - 1‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp w‖ + ‖(1 : ℂ)‖ + ‖w‖ := by
            gcongr
            exact norm_sub_le _ _
        _ = ‖Complex.exp w‖ + 1 + ‖w‖ := by rw [norm_one]
    have h3 : 1 ≤ ‖w‖ ^ (2 : ℕ) := by nlinarith
    have h4 : ‖w‖ ≤ ‖w‖ ^ (2 : ℕ) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h3) hE]

/-- `|e^{2bz}(e^q - 1 - q)| ≤ 3 |e^{bz} q|² (1 + |e^q|)`. -/
lemma norm_exp_two_mul_remainder_le (b : ℝ) (z q : ℂ) :
    ‖Complex.exp (((2 * b : ℝ) : ℂ) * z) * (Complex.exp q - 1 - q)‖ ≤
      3 * ‖Complex.exp ((b : ℂ) * z) * q‖ ^ (2 : ℕ) * (1 + ‖Complex.exp q‖) := by
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have e1 : (((2 * b : ℝ) : ℂ) * z).re = 2 * (b * z.re) := by
    simp
    ring
  have e2 : ((b : ℂ) * z).re = b * z.re := by simp
  have e3 : Real.exp (2 * (b * z.re)) = Real.exp (b * z.re) ^ (2 : ℕ) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [e1, e2, e3]
  have h := norm_exp_sub_one_sub_le q
  calc Real.exp (b * z.re) ^ (2 : ℕ) * ‖Complex.exp q - 1 - q‖
      ≤ Real.exp (b * z.re) ^ (2 : ℕ) * (3 * ‖q‖ ^ (2 : ℕ) * (1 + ‖Complex.exp q‖)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 3 * (Real.exp (b * z.re) * ‖q‖) ^ (2 : ℕ) * (1 + ‖Complex.exp q‖) := by ring

/-- The deterministic part of the splitting (6.1): if `g = a + q - q₁` on `Re z > 0`, with
`z^θ e^{a}`, `z^θ e^{a} q`, `q`, `e^{bz} q` and `e^{q}` admissible, then for tests supported in
`(-∞, 2b)` the pairing of `z^θ e^{g}` is `e^{-q₁}` times the sum of the pairings of `z^θ e^{a}`
and `z^θ e^{a} q`; the remainder `z^θ e^{a}(e^q - 1 - q)` pairs to zero (`LapPairSupport`). -/
lemma split_det (θ b : ℝ) (φ : ℝ → ℝ) (hφ : IsTest φ) (hsupp : tsupport φ ⊆ Iio (2 * b))
    (g a q : ℂ → ℂ) (q1 : ℂ) (hg : ∀ z : ℂ, 0 < z.re → g z = a z + q z - q1)
    (hF₁ : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)))
    (hF₂ : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z))
    (hq : LaplaceAdmissible q)
    (hbq : LaplaceAdmissible (fun z : ℂ => Complex.exp ((b : ℂ) * z) * q z))
    (heq : LaplaceAdmissible (fun z : ℂ => Complex.exp (q z))) :
    lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (g z)) 1 φ =
      Complex.exp (-q1) * (lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)) 1 φ +
        lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z) 1 φ) := by
  have hR : LaplaceAdmissible (fun z : ℂ => Complex.exp (q z) - 1 - q z) :=
    admissible_sub (admissible_sub heq (admissible_const 1)) hq
  have hF₃ : LaplaceAdmissible
      (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * (Complex.exp (q z) - 1 - q z)) :=
    admissible_mul hF₁ hR
  have hgrowth : ∀ η : ℝ, 0 < η → HasPolyGrowthOn (fun z : ℂ =>
      Complex.exp (((2 * b : ℝ) : ℂ) * z) *
        (z ^ (θ : ℂ) * Complex.exp (a z) * (Complex.exp (q z) - 1 - q z))) η := by
    intro (η : ℝ) (hη : 0 < η)
    have hRg : HasPolyGrowthOn (fun z : ℂ =>
        Complex.exp (((2 * b : ℝ) : ℂ) * z) * (Complex.exp (q z) - 1 - q z)) η :=
      polyGrowth_of_sq_mul (hbq.2 η hη) (heq.2 η hη)
        (fun (z : ℂ) (_ : η ≤ z.re) => norm_exp_two_mul_remainder_le b z (q z))
    refine polyGrowth_congr (polyGrowth_mul (hF₁.2 η hη) hRg) (fun (z : ℂ) (_ : η ≤ z.re) => ?_)
    ring
  have h0 : lapPair
      (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * (Complex.exp (q z) - 1 - q z)) 1 φ = 0 :=
    lapPairSupport_holds _ hF₃ (2 * b) hgrowth φ hφ hsupp 1 one_pos
  have hcongr : lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (g z)) 1 φ =
      lapPair (fun z : ℂ => Complex.exp (-q1) *
        ((z ^ (θ : ℂ) * Complex.exp (a z) + z ^ (θ : ℂ) * Complex.exp (a z) * q z) +
          z ^ (θ : ℂ) * Complex.exp (a z) * (Complex.exp (q z) - 1 - q z))) 1 φ := by
    refine lapPair_congr_line 1 φ (fun t : ℝ => ?_)
    have hz : 0 < (((1 : ℝ) : ℂ) + (t : ℂ) * I).re := by simp
    rw [hg _ hz]
    generalize ((1 : ℝ) : ℂ) + (t : ℂ) * I = w
    rw [show a w + q w - q1 = a w + q w + -q1 by ring, Complex.exp_add, Complex.exp_add]
    ring
  rw [hcongr, lapPair_const_mul, lapPair_add (admissible_add hF₁ hF₂) hF₃ hφ, h0, add_zero,
    lapPair_add hF₁ hF₂ hφ]

/-- The deterministic part of `TruncationNoContribution`: if `e^{rz}(q - q')` is admissible,
the pairings of `z^θ e^{a} q` and `z^θ e^{a} q'` agree on tests supported in `(-∞, r)`. -/
lemma trunc_det (θ r : ℝ) (φ : ℝ → ℝ) (hφ : IsTest φ) (hsupp : tsupport φ ⊆ Iio r)
    (a q q' : ℂ → ℂ)
    (hF₁ : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z)))
    (hF₂ : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z))
    (hF₂' : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q' z))
    (hd : LaplaceAdmissible (fun z : ℂ => Complex.exp ((r : ℂ) * z) * (q z - q' z))) :
    lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z) 1 φ =
      lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q' z) 1 φ := by
  have hH : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z +
      (-1) * (z ^ (θ : ℂ) * Complex.exp (a z) * q' z)) :=
    admissible_add hF₂ (admissible_mul (admissible_const (-1)) hF₂')
  have hgrowth : ∀ η : ℝ, 0 < η → HasPolyGrowthOn (fun z : ℂ => Complex.exp ((r : ℂ) * z) *
      (z ^ (θ : ℂ) * Complex.exp (a z) * q z +
        (-1) * (z ^ (θ : ℂ) * Complex.exp (a z) * q' z))) η := by
    intro (η : ℝ) (hη : 0 < η)
    refine polyGrowth_congr (polyGrowth_mul (hF₁.2 η hη) (hd.2 η hη))
      (fun (z : ℂ) (_ : η ≤ z.re) => ?_)
    ring
  have h0 : lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z +
      (-1) * (z ^ (θ : ℂ) * Complex.exp (a z) * q' z)) 1 φ = 0 :=
    lapPairSupport_holds _ hH r hgrowth φ hφ hsupp 1 one_pos
  have hlin : lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z +
      (-1) * (z ^ (θ : ℂ) * Complex.exp (a z) * q' z)) 1 φ =
      lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q z) 1 φ +
        (-1) * lapPair (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (a z) * q' z) 1 φ :=
    (lapPairLinear_holds _ _ hF₂ hF₂' φ φ hφ hφ 1 one_pos (-1) 0).1
  rw [h0] at hlin
  linear_combination -hlin

/-- The kernel identity behind `G = A + Q - Q(1)`, valid for `u > 0`, `u ≠ b`. -/
lemma kernel_split_eq (b : ℝ) (z : ℂ) (u : ℝ) (hu : 0 < u) (hub : u ≠ b) :
    noiseKernel z u =
      noiseKernelOn (Ioo 0 b) z u + qKernelOn (Ioi b) z u - qKernelOn (Ioi b) 1 u := by
  simp only [noiseKernelOn, qKernelOn]
  rcases lt_or_gt_of_ne hub with h | h
  · rw [Set.indicator_of_mem (show u ∈ Ioo 0 b from ⟨hu, h⟩),
      Set.indicator_of_notMem (show u ∉ Ioi b from fun h' : u ∈ Ioi b => absurd h' (not_lt.2 h.le)),
      Set.indicator_of_notMem (show u ∉ Ioi b from fun h' : u ∈ Ioi b => absurd h' (not_lt.2 h.le))]
    ring
  · rw [Set.indicator_of_notMem (show u ∉ Ioo 0 b from fun h' : u ∈ Ioo 0 b =>
        absurd h'.2 (not_lt.2 h.le)),
      Set.indicator_of_mem (show u ∈ Ioi b from h), Set.indicator_of_mem (show u ∈ Ioi b from h),
      noiseKernel, qKernel, qKernel, one_mul, sub_div]
    ring

/-- The kernel identity behind `Q - Q'`, for `b < r`. -/
lemma qKernelOn_sub_eq (b r : ℝ) (hbr : b < r) (z : ℂ) :
    (fun u : ℝ => qKernelOn (Ioi b) z u - qKernelOn (Ioo b r) z u) = qKernelOn (Ici r) z := by
  funext (u : ℝ)
  simp only [qKernelOn]
  by_cases h1 : b < u
  · by_cases h2 : u < r
    · rw [Set.indicator_of_mem (show u ∈ Ioi b from h1),
        Set.indicator_of_mem (show u ∈ Ioo b r from ⟨h1, h2⟩),
        Set.indicator_of_notMem (show u ∉ Ici r from fun h : u ∈ Ici r => absurd h (not_le.2 h2)),
        sub_self]
    · rw [Set.indicator_of_mem (show u ∈ Ioi b from h1),
        Set.indicator_of_notMem (show u ∉ Ioo b r from fun h : u ∈ Ioo b r => h2 h.2),
        Set.indicator_of_mem (show u ∈ Ici r from not_lt.mp h2), sub_zero]
  · rw [Set.indicator_of_notMem (show u ∉ Ioi b from h1),
      Set.indicator_of_notMem (show u ∉ Ioo b r from fun h : u ∈ Ioo b r => h1 h.1),
      Set.indicator_of_notMem (show u ∉ Ici r from fun h : u ∈ Ici r =>
        h1 (hbr.trans_le h)), sub_zero]

/-- `|y|² = e^{-2c Re z} |e^{cz} y|²`. -/
lemma enorm_sq_eq_exp_mul (c : ℝ) (z y : ℂ) :
    ‖y‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (Real.exp (-(2 * c * z.re))) *
      ‖Complex.exp ((c : ℂ) * z) * y‖ₑ ^ (2 : ℕ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [norm_mul, Complex.norm_exp, mul_pow]
  have : ((c : ℂ) * z).re = c * z.re := by simp
  rw [this, ← mul_assoc, sq (Real.exp (c * z.re)), ← Real.exp_add, ← Real.exp_add,
    show -(2 * c * z.re) + (c * z.re + c * z.re) = 0 by ring, Real.exp_zero, one_mul]

end Split

open Split in
/-- **Round 4a, block D.** The kernel of `Q_{j,b}` satisfies the hypotheses of `NoiseGVersion`:
on the ball of radius `Re z / 2`, `|e^{-wu}/√u| ≤ e^{-(Re z/2) u}/√b` for `u > b`. -/
theorem qKernelDominated : QKernelDominated := by
  intro (b : ℝ) (hb : 0 < b)
  refine ⟨fun (z : ℂ) => measurable_qKernelOn (Ioi b) measurableSet_Ioi z,
    fun (u : ℝ) (_ : 0 < u) => differentiable_qKernelOn (Ioi b) u,
    fun (z : ℂ) (hz : 0 < z.re) => ?_⟩
  refine ⟨z.re / 2, by linarith, fun u : ℝ => (Real.sqrt b)⁻¹ * Real.exp (-(z.re / 2) * u),
    memLp_exp_neg_mul (z.re / 2) (by linarith) _, ?_⟩
  intro (w : ℂ) (hw : w ∈ Metric.ball z (z.re / 2)) (u : ℝ) (_ : 0 < u)
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm _
  rw [sub_re] at hre
  have hwre : z.re / 2 ≤ w.re := by
    have := (abs_le.mp (hre.trans hw.le)).1
    linarith
  exact norm_qKernelOn_le (Ioi b) b hb Ioi_subset_Ici_self (z.re / 2) w hwre u

open Split in
/-- **Round 4a, block D.** Almost sure admissibility of the truncated processes: almost surely
`e^{A}` (`lemma52` with the truncated kernel) and `Q` (bounded second moment,
`momentToAdmissible`) are admissible, and `z^θ` is admissible for every real `θ`
(deterministically), so the exceptional set does not depend on `θ`. -/
theorem truncatedAdmissible : TruncatedAdmissible := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (b : ℝ) (S : Set ℝ) hb hS hSb (A : ℂ → Ω → ℂ)
    (Q : ℂ → Ω → ℂ) hAm hQm hAd hQd hAv hQv
  filter_upwards [ae_admissible_exp_A hμ hW isReal j b A hAm hAd hAv,
    ae_admissible_Q hμ hW isReal j S hS b hb hSb Q hQm hQd hQv] with (x : Ω) hEx hQx
  intro (θ : ℝ)
  have h1 : LaplaceAdmissible (fun z : ℂ => z ^ (θ : ℂ) * Complex.exp (A z x)) :=
    admissible_mul (admissible_cpow θ) hEx
  exact ⟨h1, admissible_mul h1 hQx⟩

open Split in
/-- **Round 4a, block D.** `TruncationNoContribution` without hypotheses. `Q - Q'` is almost
surely, at each `z`, the noise integral of `qKernelOn (Ici r) z` (linearity of the white noise
and `qKernelOn_sub_eq`), so `e^{rz}(Q - Q')` has a bounded second moment on `Re z ≥ η` and is
almost surely admissible (`ae_admissible_exp_mul`). Then `LapPairSupport` kills the pairing of
`z^θ e^{A}(Q - Q')` with tests supported in `(-∞, r)` (`trunc_det`). -/
theorem Split.truncationNoContribution' : TruncationNoContribution := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (b : ℝ) (r : ℝ) hb hbr (A : ℂ → Ω → ℂ) (Q : ℂ → Ω → ℂ)
    (Q' : ℂ → Ω → ℂ) hAm hQm hQ'm hAd hQd hQ'd hAv hQv hQ'v
  have hr : 0 < r := hb.trans hbr
  have hT := truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioi b) hb measurableSet_Ioi
    subset_rfl A Q hAm hQm hAd hQd hAv hQv
  have hT' := truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioo b r) hb measurableSet_Ioo
    Ioo_subset_Ioi_self A Q' hAm hQ'm hAd hQ'd hAv hQ'v
  have hYv : ∀ z : ℂ, 0 < z.re →
      (fun x : Ω => Q z x - Q' z x) =ᵐ[μ] noiseGval isReal W j (qKernelOn (Ici r) z) := by
    intro (z : ℂ) (hz : 0 < z.re)
    have hk1 := memLp_qKernelOn (Ioi b) measurableSet_Ioi b hb Ioi_subset_Ici_self z hz
    have hk2 := memLp_qKernelOn (Ioo b r) measurableSet_Ioo b hb
      (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self) z hz
    filter_upwards [hQv z hz, hQ'v z hz, noiseGval_sub hW isReal j hk1 hk2] with (x : Ω) h1 h2 h3
    rw [h1, h2, ← h3, qKernelOn_sub_eq b r hbr z]
  have hD := ae_admissible_exp_mul hμ hW isReal j (Ici r) measurableSet_Ici r r le_rfl hr
    subset_rfl (fun (z : ℂ) (x : Ω) => Q z x - Q' z x) (hQm.sub hQ'm)
    (by filter_upwards [hQd, hQ'd] with (x : Ω) h h' using h.sub h') hYv
  filter_upwards [hT, hT', hD] with (x : Ω) hTx hT'x hDx
  intro (θ : ℝ) (φ : ℝ → ℝ) hφ hsupp
  exact trunc_det θ r φ hφ hsupp (fun z : ℂ => A z x) (fun z : ℂ => Q z x)
    (fun z : ℂ => Q' z x) (hTx θ).1 (hTx θ).2 (hT'x θ).2 hDx

set_option linter.unusedVariables false in
/-- **Round 4a, block D.** Noise to the right of `r` does not contribute to pairings with tests
supported in `(-∞, r)`. The hypothesis `VersionAdditive` is not needed: see
`Split.truncationNoContribution'`, which uses only the almost sure linearity at each `z`. -/
theorem truncationNoContribution (hva : VersionAdditive) : TruncationNoContribution :=
  Split.truncationNoContribution'

open Split in
/-- **Round 4a, block D.** The splitting (6.1) in pairing form. The first conjunct is
`VersionAdditive` with `k = noiseKernel`, `k₁ = noiseKernelOn (Ioo 0 b)`, `k₂ = qKernelOn (Ioi b)`,
`k₃ z = qKernelOn (Ioi b) 1` and `G₃` the constant `Q 1` (the kernels agree for `u ≠ b`). The
second is `split_det`, with almost sure admissibility of `z^θ e^{A}`, `z^θ e^{A} Q`
(`truncatedAdmissible`), `Q`, `e^{bz} Q` (`ae_admissible_exp_mul`) and `e^{Q}`
(`ae_admissible_exp_Q`). -/
theorem splitPairing (hva : VersionAdditive) : SplitPairing := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (b : ℝ) hb (G : ℂ → Ω → ℂ) (A : ℂ → Ω → ℂ)
    (Q : ℂ → Ω → ℂ) hGm hAm hQm hGd hAd hQd hGv hAv hQv
  have hSd : Ioi b ⊆ Ici b := Ioi_subset_Ici_self
  have h1re : (0 : ℝ) < (1 : ℂ).re := by simp
  have hmem : ∀ z : ℂ, 0 < z.re →
      MemLp (noiseKernelOn (Ioo 0 b) z) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      MemLp (qKernelOn (Ioi b) z) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      MemLp ((fun _ : ℂ => qKernelOn (Ioi b) 1) z) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun (z : ℂ) (hz : 0 < z.re) =>
      ⟨(noiseKernelBound.1 z hz).indicator measurableSet_Ioo.nullMeasurableSet,
        memLp_qKernelOn (Ioi b) measurableSet_Ioi b hb hSd z hz,
        memLp_qKernelOn (Ioi b) measurableSet_Ioi b hb hSd 1 h1re⟩
  have hker : ∀ z : ℂ, 0 < z.re → ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      noiseKernel z u = noiseKernelOn (Ioo 0 b) z u + qKernelOn (Ioi b) z u -
        (fun _ : ℂ => qKernelOn (Ioi b) 1) z u := by
    intro (z : ℂ) (_ : 0 < z.re)
    have hne : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ≠ b :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton b))
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with (u : ℝ) hub hu
    exact kernel_split_eq b z u hu hub
  have h1 := hva Ω μ hμ m W hW isReal j noiseKernel (noiseKernelOn (Ioo 0 b)) (qKernelOn (Ioi b))
    (fun _ : ℂ => qKernelOn (Ioi b) 1) hmem hker G A Q (fun (_ : ℂ) (x : Ω) => Q 1 x)
    (hGd.mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => G z x) {z : ℂ | 0 < z.re}) =>
      hx.continuousOn)
    (hAd.mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => A z x) {z : ℂ | 0 < z.re}) =>
      hx.continuousOn)
    (hQd.mono fun (x : Ω) (hx : DifferentiableOn ℂ (fun z : ℂ => Q z x) {z : ℂ | 0 < z.re}) =>
      hx.continuousOn)
    (Eventually.of_forall fun (x : Ω) => continuousOn_const) hGv hAv hQv
    (fun (z : ℂ) (_ : 0 < z.re) => hQv 1 h1re)
  have hT := truncatedAdmissible Ω μ hμ m W hW isReal j b (Ioi b) hb measurableSet_Ioi
    subset_rfl A Q hAm hQm hAd hQd hAv hQv
  have hQa := ae_admissible_Q hμ hW isReal j (Ioi b) measurableSet_Ioi b hb subset_rfl Q hQm
    hQd hQv
  have hbQ := ae_admissible_exp_mul hμ hW isReal j (Ioi b) measurableSet_Ioi b b le_rfl hb hSd Q
    hQm hQd hQv
  have heQ := ae_admissible_exp_Q hμ hW isReal j (Ioi b) measurableSet_Ioi b hb hSd Q hQm hQd hQv
  filter_upwards [h1, hT, hQa, hbQ, heQ] with (x : Ω) h1x hTx hQx hbQx heQx
  refine ⟨h1x, fun (θ : ℝ) (φ : ℝ → ℝ) hφ hsupp => ?_⟩
  exact split_det θ b φ hφ hsupp (fun z : ℂ => G z x) (fun z : ℂ => A z x) (fun z : ℂ => Q z x)
    (Q 1 x) h1x (hTx θ).1 (hTx θ).2 hQx hbQx heQx

open Split in
/-- **Round 4a, block D.** For `0 < h < b` the noise integral of `qKernel` on `(h, b)` tends to `0`
almost surely along the integers: at `z = n + 1`, `E|Q(z)|² ≤ e^{-2h(n+1)} C`
(`lintegral_exp_mul_noiseGval_le` with `c = d = h`, `η = 1`), so `E ∑_n |Q(n+1)|² < ∞`, hence
almost surely `∑_n |Q(n+1)|² < ∞` and `Q(n+1) → 0`. Only countably many points are used. -/
theorem qDecay : QDecay := by
  intro (Ω : Type) _ (μ : Measure Ω) hμ (m : ℕ) (W : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) hW
    (isReal : Fin m → Prop) (j : Fin m) (h : ℝ) (b : ℝ) hh _ (Q : ℂ → Ω → ℂ) hQv
  have hSd : Ioo h b ⊆ Ici h := Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self
  set Y : ℕ → Ω → ℂ := fun (n : ℕ) =>
    noiseGval isReal W j (qKernelOn (Ioo h b) (((n + 1 : ℕ) : ℂ)))
  have hYm : ∀ n : ℕ, Measurable (Y n) := fun (n : ℕ) => measurable_noiseGval hW isReal j _
  set C : ℝ := 2 * ∫ u in Ioi (0 : ℝ), Real.exp (2 * 1 * h) / h * Real.exp (-(2 * 1) * u)
    with hC
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg zero_le_two (integral_nonneg fun (u : ℝ) => by positivity)
  have hmom : ∀ n : ℕ, ∫⁻ x : Ω, ‖Y n x‖ₑ ^ (2 : ℕ) ∂μ ≤
      ENNReal.ofReal (C * Real.exp ((n : ℝ) * (-(2 * h)))) := by
    intro (n : ℕ)
    have hz : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℂ)).re := by
      rw [Complex.natCast_re]
      exact_mod_cast Nat.succ_pos n
    have h1 := lintegral_exp_mul_noiseGval_le hW isReal j (Ioo h b) measurableSet_Ioo h h le_rfl
      hh hSd 1 one_pos (((n + 1 : ℕ) : ℂ)) hz
    have e : ∀ x : Ω, ‖Y n x‖ₑ ^ (2 : ℕ) =
        ENNReal.ofReal (Real.exp (-(2 * h * (((n + 1 : ℕ) : ℂ)).re))) *
          ‖Complex.exp ((h : ℂ) * (((n + 1 : ℕ) : ℂ))) * Y n x‖ₑ ^ (2 : ℕ) :=
      fun (x : Ω) => enorm_sq_eq_exp_mul h _ _
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (Real.exp (-(2 * h * (((n + 1 : ℕ) : ℂ)).re))) *
          ∫⁻ x : Ω, ‖Complex.exp ((h : ℂ) * (((n + 1 : ℕ) : ℂ))) * Y n x‖ₑ ^ (2 : ℕ) ∂μ
        ≤ ENNReal.ofReal (Real.exp (-(2 * h * (((n + 1 : ℕ) : ℂ)).re))) * ENNReal.ofReal C := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-(2 * h * (((n + 1 : ℕ) : ℂ)).re)) * C) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (C * Real.exp ((n : ℝ) * (-(2 * h)))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_left _ hC0
          apply Real.exp_le_exp.2
          rw [Complex.natCast_re]
          push_cast
          nlinarith
  have hsummable : Summable (fun n : ℕ => C * Real.exp ((n : ℝ) * (-(2 * h)))) :=
    (Real.summable_exp_nat_mul_iff.2 (by linarith)).mul_left C
  have hsum : ∫⁻ x : Ω, ∑' n : ℕ, ‖Y n x‖ₑ ^ (2 : ℕ) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun (n : ℕ) => ((hYm n).eNorm.pow_const 2).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmom)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun (n : ℕ) => by positivity) hsummable]
    exact ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (fun x : Ω => ∑' n : ℕ, ‖Y n x‖ₑ ^ (2 : ℕ)) μ :=
    AEMeasurable.tsum fun (n : ℕ) => ((hYm n).eNorm.pow_const 2).aemeasurable
  have hagree : ∀ᵐ x ∂μ, ∀ n : ℕ, Q (((n + 1 : ℕ) : ℂ)) x = Y n x := by
    rw [ae_all_iff]
    intro (n : ℕ)
    have hz : 0 < (((n + 1 : ℕ) : ℂ)).re := by
      rw [Complex.natCast_re]
      exact_mod_cast Nat.succ_pos n
    exact hQv _ hz
  filter_upwards [ae_lt_top' hmeas hsum, hagree] with (x : Ω) hx hxa
  have h0 : Tendsto (fun n : ℕ => ‖Y n x‖ₑ ^ (2 : ℕ)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 : Tendsto (fun n : ℕ => ‖Y n x‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa [Function.comp_def, ENNReal.toReal_pow, toReal_eNorm] using this
  have h3 : Tendsto (fun n : ℕ => ‖Y n x‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  have h4 : Tendsto (fun n : ℕ => Y n x) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 h3
  rw [← tendsto_add_atTop_iff_nat 1]
  exact Tendsto.congr (fun (n : ℕ) => (hxa n).symm) h4

end

end LocalSigns
