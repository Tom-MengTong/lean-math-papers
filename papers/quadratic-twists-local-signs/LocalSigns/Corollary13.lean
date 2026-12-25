import LocalSigns.Theorem12
import LocalSigns.Fekete

set_option autoImplicit false

/-!
# Corollary 1.3 (ii), (iii) and the integer-point variant from Theorem 2.1 (round 5b, block M3)

§7 of the paper, "Proof of Corollary 1.3". `Theorem_2_1` is used only as a hypothesis,
through its second conjunct (2.8), for the data `λ = 1`, `K₁ = √t 1_{(0,1]}`, `K₂ = √t e^{-t}` of
§3.3 (`SharpSmooth.hyp`), with the scales `T₋ = 2L^α` and `T₊ = L^β/2`, `L = log X`.

* (2.8) and the coordinates of `Theorem12.lean` (`iInf_directions_le`, with the window
  `(e^{-T₊}, e^{-T₋})` written as `windowI 1 (T₊/T₋) T₋`) give that the infimum over pairs
  `(u, v) ≠ 0` of the counts of `u S_χ + v A_χ` on `J = (e^{T₋}, e^{T₊})`, divided by
  `log(T₊/T₋) = (β - α) log L - log 4`, tends to `+∞` in probability (`zy_tendsto`).
* For `X < q ≤ 2X` and large `X`: `(log q)^α ≤ 2^α L^α ≤ T₋` and `2T₊ = L^β ≤ (log q)^β`, and
  `log log q ≤ log 2 + log L`. Given `B`, the normalization `log log q` is compared with
  `log(T₊/T₋)` through `B' = 2 max(B, 0)/(β - α)` (`of_Zy`). So each target follows once its count
  is eventually at least the count on `J`.
* (ii): `J` lies in the window `(log q)^α < log y < (log q)^β`; monotonicity.
* (iii): the pair `(0, 1)`. By `feketeIdentity` and `charPeriodic`,
  `F_χ(e^{-1/y}) = (1 - e^{-q/y}) A_χ(y)` with a positive factor, and `y ↦ e^{-1/y}` is
  increasing. For `y ∈ J`, `t = e^{-1/y}` satisfies `1/(y+1) ≤ 1 - t < 1/y`, so `t` lies in the
  window `e^{-(log q)^β} < 1 - t < e^{-(log q)^α}` once `T₊ ≥ 1` (then
  `e^{T₊} + 1 ≤ e^{2T₊} ≤ e^{(log q)^β}`). This window is an interval, and
  `oddRootsFromChanges` turns sign changes of `F_χ` into sign-changing zeros. The slack in the
  scales makes the manuscript's inner window `α < α' < β' < β` unnecessary.
* Integer points: the pair `(1, 0)`. For `y ∈ J`, `⌊y⌋ > y - 1 > e^{T₋} - 1 ≥ e^{(log q)^α}`
  once `L^α ≥ 1/(2 - 2^α)` (`Theorem12.exp_add_one_le`, using `2^α < 2`), so
  `signChanges_le_signChanges_natCast` applies.
-/

namespace LocalSigns

open Real Set Filter Topology Classical
open scoped ENNReal

noncomputable section

namespace Corollary13

open Theorem12 SharpSmooth

/-! ### Convergence in probability with a change of normalization -/

/-- If `Z ≤ Z'` eventually on the samples, and each multiple of `g'` is eventually bounded on the
samples by some multiple of `g`, then `Z / g → +∞` in probability gives `Z' / g' → +∞`. -/
lemma tendstoInProbTopDiv_mono {S : ℝ → Finset ℤ} {Z Z' : ℝ → ℤ → ℕ∞} {g g' : ℝ → ℤ → ℝ}
    (hle : ∀ᶠ (X : ℝ) in atTop, ∀ D : ℤ, D ∈ S X → Z X D ≤ Z' X D)
    (hg : ∀ B : ℝ, ∃ B' : ℝ, ∀ᶠ (X : ℝ) in atTop, ∀ D : ℤ, D ∈ S X → B * g' X D ≤ B' * g X D)
    (hZ : TendstoInProbTopDiv S Z g) : TendstoInProbTopDiv S Z' g' := by
  intro (B : ℝ)
  obtain ⟨(B' : ℝ), (hB' : ∀ᶠ (X : ℝ) in atTop, ∀ D : ℤ, D ∈ S X → B * g' X D ≤ B' * g X D)⟩ := hg B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ B')
    (Eventually.of_forall fun (X : ℝ) => ?_) ?_
  · unfold proportion
    positivity
  · filter_upwards [hle, hB'] with (X : ℝ) (hX : ∀ D : ℤ, D ∈ S X → Z X D ≤ Z' X D)
      (hXB : ∀ D : ℤ, D ∈ S X → B * g' X D ≤ B' * g X D)
    refine proportion_mono (S X) fun (D : ℤ) (hD : D ∈ S X)
      (h : ((Z' X D : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (B * g' X D)) => ?_
    calc ((Z X D : ℕ∞) : ℝ≥0∞) ≤ ((Z' X D : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 (hX D hD)
      _ ≤ ENNReal.ofReal (B * g' X D) := h
      _ ≤ ENNReal.ofReal (B' * g X D) := ENNReal.ofReal_le_ofReal (hXB D hD)

/-! ### Conductors -/

/-- The conductor of a sample point at size `X` lies in `(X, 2X]`. -/
lemma conductor_mem {s : Sample} {X : ℝ} {D : ℤ} (hD : D ∈ s.points X) :
    X < (s.conductor D : ℝ) ∧ (s.conductor D : ℝ) ≤ 2 * X := by
  rcases s with ⟨(M : ℕ), (a : ℕ), (hM : 0 < M), (ha : Nat.Coprime a M)⟩ | ⟨(σ : Option Bool)⟩
  · simp only [Sample.points, Finset.mem_filter, Finset.mem_Icc] at hD
    obtain ⟨⟨(h0 : 0 ≤ D), -⟩, -, (h1 : X < (D : ℝ)), (h2 : (D : ℝ) ≤ 2 * X), -⟩ := hD
    have e : ((D.toNat : ℕ) : ℝ) = (D : ℝ) := by
      have h : (((D.toNat : ℕ) : ℤ) : ℝ) = (D : ℝ) :=
        congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
      rwa [Int.cast_natCast] at h
    simp only [Sample.conductor]
    rw [e]
    exact ⟨h1, h2⟩
  · simp only [Sample.points, Finset.mem_filter] at hD
    obtain ⟨-, -, (h1 : X < ((|D| : ℤ) : ℝ)), (h2 : |(D : ℝ)| ≤ 2 * X), -⟩ := hD
    simp only [Sample.conductor]
    rw [Nat.cast_natAbs]
    exact ⟨h1, by rw [Int.cast_abs]; exact h2⟩

/-! ### The scales -/

/-- `T₋ = 2 L^α`, `L = log X`. -/
def Tm (α X : ℝ) : ℝ := 2 * log X ^ α

/-- `T₊ = L^β / 2`, `L = log X`. -/
def Tp (β X : ℝ) : ℝ := log X ^ β / 2

lemma Tp_nonneg (β : ℝ) {X : ℝ} (hX : 1 ≤ X) : 0 ≤ Tp β X := by
  unfold Tp
  have := Real.rpow_nonneg (Real.log_nonneg hX) β
  positivity

lemma Tm_pos (α : ℝ) {X : ℝ} (hX : 1 < X) : 0 < Tm α X := by
  unfold Tm
  have := Real.rpow_pos_of_pos (Real.log_pos hX) α
  positivity

lemma ratio_eq (α β : ℝ) {X : ℝ} (hX : 1 < X) : Tp β X / Tm α X = log X ^ (β - α) / 4 := by
  have hL : 0 < log X := Real.log_pos hX
  have hα : 0 < log X ^ α := Real.rpow_pos_of_pos hL α
  unfold Tp Tm
  rw [Real.rpow_sub hL]
  field_simp
  ring

lemma log_ratio_eq (α β : ℝ) {X : ℝ} (hX : 1 < X) :
    log (Tp β X / Tm α X) = (β - α) * log (log X) - log 4 := by
  have hL : 0 < log X := Real.log_pos hX
  rw [ratio_eq α β hX, Real.log_div (Real.rpow_pos_of_pos hL _).ne' (by norm_num),
    Real.log_rpow hL]

lemma tendsto_log_rpow {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun (X : ℝ) => log X ^ γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_log_atTop

/-- `T₊ ≤ L / (log L)²` for large `X`, since `β < 1`. -/
lemma Tp_le (β : ℝ) (hβ : β < 1) :
    ∀ᶠ (X : ℝ) in atTop, Tp β X ≤ log X / log (log X) ^ 2 := by
  have hε : 0 < (1 - β) / 2 := by linarith
  have h1 : ∀ᶠ (L : ℝ) in atTop, ‖log L‖ ≤ 1 * ‖L ^ ((1 - β) / 2)‖ :=
    (isLittleO_log_rpow_atTop hε).bound one_pos
  have h3 : ∀ᶠ (L : ℝ) in atTop, log L ≤ L ^ ((1 - β) / 2) ∧ 1 < log L ∧ 0 < L := by
    filter_upwards [h1, tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop 0] with
      (L : ℝ) (hL1 : ‖log L‖ ≤ 1 * ‖L ^ ((1 - β) / 2)‖) (hL2 : 1 < log L) (hL3 : 0 < L)
    refine ⟨?_, hL2, hL3⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hL3 _)] at hL1
    exact hL1
  filter_upwards [tendsto_log_atTop.eventually h3] with (X : ℝ)
    (hX : log (log X) ≤ log X ^ ((1 - β) / 2) ∧ 1 < log (log X) ∧ 0 < log X)
  obtain ⟨(hA : log (log X) ≤ log X ^ ((1 - β) / 2)), (hB : 1 < log (log X)),
    (hC : 0 < log X)⟩ := hX
  have hsq : log (log X) ^ 2 ≤ log X ^ (1 - β) := by
    have e : (log X ^ ((1 - β) / 2)) ^ 2 = log X ^ (1 - β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
      congr 1
      push_cast
      ring
    rw [← e]
    exact pow_le_pow_left₀ (by linarith) hA 2
  have hpos : 0 < log (log X) ^ 2 := by positivity
  have hLβ : 0 < log X ^ β := Real.rpow_pos_of_pos hC β
  have hmul : log X ^ β * log X ^ (1 - β) = log X := by
    rw [← Real.rpow_add hC]
    simp
  unfold Tp
  rw [le_div_iff₀ hpos]
  calc log X ^ β / 2 * log (log X) ^ 2 ≤ log X ^ β * log X ^ (1 - β) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq hLβ.le]
    _ = log X := hmul

/-- The hypotheses of (2.8) for `T₋ = 2L^α`, `T₊ = L^β/2`. -/
lemma scales {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    Tendsto (Tm α) atTop atTop ∧ (∀ᶠ (X : ℝ) in atTop, Tp β X ≤ log X / log (log X) ^ 2) ∧
      Tendsto (fun (X : ℝ) => Tp β X / Tm α X) atTop atTop := by
  refine ⟨(tendsto_log_rpow hα).const_mul_atTop two_pos, Tp_le β hβ, ?_⟩
  refine ((tendsto_log_rpow (sub_pos.2 hαβ)).atTop_div_const (by norm_num : (0 : ℝ) < 4)).congr'
    ?_
  filter_upwards [eventually_gt_atTop 1] with (X : ℝ) (hX : 1 < X)
  exact (ratio_eq α β hX).symm

/-- `log q ≤ 2 log X` and `log X < log q` for `X < q ≤ 2X`, `X ≥ 2`. -/
lemma log_bounds {X q : ℝ} (hX : 2 ≤ X) (hXq : X < q) (hq : q ≤ 2 * X) :
    0 < log X ∧ log X < log q ∧ log q ≤ 2 * log X := by
  have hX0 : 0 < X := by linarith
  have h1 : 0 < log X := Real.log_pos (by linarith)
  have h2 : log X < log q := Real.log_lt_log hX0 hXq
  have h3 : log q ≤ log (2 * X) := Real.log_le_log (by linarith) hq
  have h4 : log (2 * X) = log 2 + log X := Real.log_mul (by norm_num) hX0.ne'
  have h5 : log 2 ≤ log X := Real.log_le_log (by norm_num) hX
  exact ⟨h1, h2, by linarith⟩

/-- The window bounds: `(log q)^α ≤ 2^α L^α ≤ T₋` and `2 T₊ ≤ (log q)^β`. -/
lemma scale_bounds {α β X q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hX : 2 ≤ X)
    (hXq : X < q) (hq : q ≤ 2 * X) :
    log q ^ α ≤ 2 ^ α * log X ^ α ∧ 2 ^ α * log X ^ α ≤ Tm α X ∧ 2 * Tp β X ≤ log q ^ β := by
  obtain ⟨(hL : 0 < log X), (hLq : log X < log q), (hq2 : log q ≤ 2 * log X)⟩ :=
    log_bounds hX hXq hq
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.mul_rpow (by norm_num) hL.le]
    exact Real.rpow_le_rpow (by linarith) hq2 hα.le
  · unfold Tm
    have h2 : (2 : ℝ) ^ α ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
      rwa [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hL α).le
  · unfold Tp
    have := Real.rpow_le_rpow hL.le hLq.le hβ.le
    linarith

lemma two_rpow_lt {α : ℝ} (hα1 : α < 1) : (2 : ℝ) ^ α < 2 := by
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα1
  rwa [Real.rpow_one] at this

/-! ### From (2.8) to the window `J = (e^{T₋}, e^{T₊})` in `y` -/

lemma Ioo_eq_windowI {a b : ℝ} (h : a ≠ 0) : Ioo (exp (-b)) (exp (-a)) = windowI 1 (b / a) a := by
  unfold windowI
  rw [div_mul_cancel₀ b h, one_mul]

lemma windowJ_eq {a b : ℝ} (h : a ≠ 0) : windowJ 1 (b / a) a = Ioo (exp a) (exp b) := by
  unfold windowJ
  rw [div_mul_cancel₀ b h, one_mul]

/-- The infimum over pairs `(u, v) ≠ 0` of the counts of `u S_χ + v A_χ` on
`J = (e^{T₋}, e^{T₊})`. -/
def Zy (s : Sample) (α β X : ℝ) (D : ℤ) : ℕ∞ :=
  ⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
    signChanges (fun (y : ℝ) => uv.1 * sharpSum (s.char D) y + uv.2 * smoothSum (s.char D) y)
      (Ioo (exp (Tm α X)) (exp (Tp β X)))

/-- (2.8) for the data of §3.3, read on `J` through `x = 1/y`. -/
lemma zy_tendsto (h21 : Theorem_2_1) (s : Sample) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : β < 1) :
    TendstoInProbTopDiv s.points (Zy s α β) (fun (X : ℝ) (_ : ℤ) => log (Tp β X / Tm α X)) := by
  obtain ⟨(hTm : Tendsto (Tm α) atTop atTop),
    (hTp : ∀ᶠ (X : ℝ) in atTop, Tp β X ≤ log X / log (log X) ^ 2),
    (hratio : Tendsto (fun (X : ℝ) => Tp β X / Tm α X) atTop atTop)⟩ := scales hα hαβ hβ
  have h := (h21 1 A1 W1 SharpSmooth.hyp.1 SharpSmooth.hyp.2 s).2 (Tm α) (Tp β) hTm hTp hratio
  refine tendstoInProbTopDiv_mono ?_ (fun (B : ℝ) => ⟨B, Eventually.of_forall
    fun (X : ℝ) (D : ℤ) (_ : D ∈ s.points X) => le_rfl⟩) h
  filter_upwards [eventually_gt_atTop 1] with (X : ℝ) (hX : 1 < X) (D : ℤ) (_ : D ∈ s.points X)
  have hTm0 : Tm α X ≠ 0 := (Tm_pos α hX).ne'
  rw [Ioo_eq_windowI hTm0]
  unfold Zy
  rw [← windowJ_eq hTm0]
  exact iInf_directions_le (s.char D) 1 (Tp β X / Tm α X) (Tm α X)

/-- **The common reduction.** A count that is eventually at least the count on `J`, on the
samples, tends to `+∞` in probability after division by `log log q`. -/
lemma of_Zy (h21 : Theorem_2_1) {s : Sample} {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    {Z : ℝ → ℤ → ℕ∞} (hZ : ∀ᶠ (X : ℝ) in atTop, ∀ D : ℤ, D ∈ s.points X → Zy s α β X D ≤ Z X D) :
    TendstoInProbTopDiv s.points Z (fun (_ : ℝ) (D : ℤ) => log (log (s.conductor D : ℝ))) := by
  refine tendstoInProbTopDiv_mono hZ (fun (B : ℝ) => ?_) (zy_tendsto h21 s hα hαβ hβ)
  set M : ℝ := max B 0 with hM
  refine ⟨2 * M / (β - α), ?_⟩
  have hK : ∀ᶠ (X : ℝ) in atTop, log 2 + 2 * log 4 / (β - α) ≤ log (log X) :=
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop _
  filter_upwards [hK, eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1] with
    (X : ℝ) (hKX : log 2 + 2 * log 4 / (β - α) ≤ log (log X)) (hX : 2 ≤ X) (hL1 : 1 ≤ log X)
    (D : ℤ) (hD : D ∈ s.points X)
  obtain ⟨(hq1 : X < (s.conductor D : ℝ)), (hq2 : (s.conductor D : ℝ) ≤ 2 * X)⟩ :=
    conductor_mem hD
  obtain ⟨(hL : 0 < log X), (hLq : log X < log (s.conductor D : ℝ)),
    (hq2L : log (s.conductor D : ℝ) ≤ 2 * log X)⟩ := log_bounds hX hq1 hq2
  have hllq : log (log (s.conductor D : ℝ)) ≤ log 2 + log (log X) := by
    rw [← Real.log_mul (by norm_num) hL.ne']
    exact Real.log_le_log (by linarith) hq2L
  have hllq0 : 0 ≤ log (log (s.conductor D : ℝ)) := Real.log_nonneg (by linarith)
  rw [log_ratio_eq α β (by linarith)]
  have hM0 : 0 ≤ M := le_max_right B 0
  have hBM : B ≤ M := le_max_left B 0
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have e : 2 * M / (β - α) * ((β - α) * log (log X) - log 4) =
      2 * M * log (log X) - M * (2 * log 4 / (β - α)) := by
    field_simp
  rw [e]
  have h1 : B * log (log (s.conductor D : ℝ)) ≤ M * log (log (s.conductor D : ℝ)) :=
    mul_le_mul_of_nonneg_right hBM hllq0
  have h2 : M * log (log (s.conductor D : ℝ)) ≤ M * (log 2 + log (log X)) :=
    mul_le_mul_of_nonneg_left hllq hM0
  have h3 : M * (log 2 + 2 * log 4 / (β - α)) ≤ M * log (log X) :=
    mul_le_mul_of_nonneg_left hKX hM0
  nlinarith

/-- Points of `J` have `log y ∈ (T₋, T₊)`. -/
lemma mem_J {a b y : ℝ} (hy : y ∈ Ioo (exp a) (exp b)) : 0 < y ∧ a < log y ∧ log y < b := by
  have hy0 : 0 < y := lt_trans (exp_pos _) hy.1
  exact ⟨hy0, (Real.lt_log_iff_exp_lt hy0).2 hy.1, (Real.log_lt_iff_lt_exp hy0).2 hy.2⟩

/-- For large `X` and `X < q ≤ 2X`, `J` lies in the wide window. -/
lemma J_subset {α β X q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hX : 2 ≤ X)
    (hXq : X < q) (hq : q ≤ 2 * X) :
    Ioo (exp (Tm α X)) (exp (Tp β X)) ⊆
      {y : ℝ | log q ^ α < log y ∧ log y < log q ^ β ∧ 0 < y} := by
  intro (y : ℝ) (hy : y ∈ Ioo (exp (Tm α X)) (exp (Tp β X)))
  obtain ⟨(hy0 : 0 < y), (h1 : Tm α X < log y), (h2 : log y < Tp β X)⟩ := mem_J hy
  obtain ⟨(b1 : log q ^ α ≤ 2 ^ α * log X ^ α), (b2 : 2 ^ α * log X ^ α ≤ Tm α X),
    (b3 : 2 * Tp β X ≤ log q ^ β)⟩ := scale_bounds hα hα1 hβ hX hXq hq
  have hTp : 0 ≤ Tp β X := Tp_nonneg β (by linarith)
  exact ⟨by linarith, by linarith, hy0⟩

/-! ### Fekete polynomials -/

/-- `B` sign changes of a real polynomial on an order-connected set give `B` distinct
sign-changing zeros there (`oddRootsFromChanges`), so the count is at most their number. -/
lemma signChanges_le_signChangingZeros (F : Polynomial ℝ) {I : Set ℝ} (hI : I.OrdConnected) :
    signChanges (fun (t : ℝ) => F.eval t) I ≤ (signChangingZeros F I : ℕ∞) := by
  refine not_lt.1 fun (hlt : ((signChangingZeros F I : ℕ) : ℕ∞) <
      signChanges (fun (t : ℝ) => F.eval t) I) => ?_
  have hle : ((signChangingZeros F I + 1 : ℕ) : ℕ∞) ≤
      signChanges (fun (t : ℝ) => F.eval t) I := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  have hcon : signChangingZeros F I + 1 ≤ signChangingZeros F I :=
    oddRootsFromChanges F I _ hI hle
  omega

/-- The window `e^{-b} < 1 - t < e^{-a}` is an interval. -/
lemma feketeWindow_ordConnected (a b : ℝ) :
    {t : ℝ | exp (-b) < 1 - t ∧ 1 - t < exp (-a)}.OrdConnected := by
  refine ⟨fun (x : ℝ) (hx : x ∈ {t : ℝ | exp (-b) < 1 - t ∧ 1 - t < exp (-a)}) (z : ℝ)
    (hz : z ∈ {t : ℝ | exp (-b) < 1 - t ∧ 1 - t < exp (-a)}) (t : ℝ) (ht : t ∈ Icc x z) => ?_⟩
  obtain ⟨(hx1 : exp (-b) < 1 - x), (hx2 : 1 - x < exp (-a))⟩ := hx
  obtain ⟨(hz1 : exp (-b) < 1 - z), (hz2 : 1 - z < exp (-a))⟩ := hz
  obtain ⟨(ht1 : x ≤ t), (ht2 : t ≤ z)⟩ := ht
  exact ⟨by linarith, by linarith⟩

/-- For `y ∈ J` and large `X`, `t = e^{-1/y}` lies in the window
`e^{-(log q)^β} < 1 - t < e^{-(log q)^α}`: `1/(y+1) ≤ 1 - t < 1/y`. -/
lemma fekete_mem {α β X q y : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hX : 2 ≤ X)
    (hXq : X < q) (hq : q ≤ 2 * X) (hTp : 1 ≤ Tp β X)
    (hy : y ∈ Ioo (exp (Tm α X)) (exp (Tp β X))) :
    exp (-(log q ^ β)) < 1 - exp (-(1 / y)) ∧ 1 - exp (-(1 / y)) < exp (-(log q ^ α)) := by
  obtain ⟨(hy0 : 0 < y), -, -⟩ := mem_J hy
  obtain ⟨(b1 : log q ^ α ≤ 2 ^ α * log X ^ α), (b2 : 2 ^ α * log X ^ α ≤ Tm α X),
    (b3 : 2 * Tp β X ≤ log q ^ β)⟩ := scale_bounds hα hα1 hβ hX hXq hq
  have hy1 : exp (Tm α X) < y := hy.1
  have hy2 : y < exp (Tp β X) := hy.2
  set E : ℝ := exp (-(1 / y)) with hEdef
  have hE0 : 0 < E := exp_pos _
  constructor
  · have hEe : E * exp (1 / y) = 1 := by
      rw [hEdef, ← Real.exp_add]
      simp
    have he : 1 / y + 1 ≤ exp (1 / y) := Real.add_one_le_exp _
    have h3 : E * (1 / y + 1) ≤ 1 := by
      calc E * (1 / y + 1) ≤ E * exp (1 / y) := mul_le_mul_of_nonneg_left he hE0.le
        _ = 1 := hEe
    have h4 : E * (y + 1) ≤ y := by
      have e : E * (y + 1) = y * (E * (1 / y + 1)) := by
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_right hy0.le h3
    have hkey : 1 ≤ (1 - E) * (y + 1) := by
      have e : (1 - E) * (y + 1) = (y + 1) - E * (y + 1) := by ring
      rw [e]
      linarith
    have h5 : exp (Tp β X) + 1 ≤ exp (log q ^ β) := by
      have h := exp_add_one_le (c := 1) (c' := 2) (t := Tp β X) one_pos one_lt_two
        (by norm_num; exact hTp)
      rw [one_mul] at h
      exact h.trans (Real.exp_le_exp.2 b3)
    have h6 : y + 1 < exp (log q ^ β) := by linarith
    have h7 : exp (-(log q ^ β)) * (y + 1) < 1 := by
      rw [Real.exp_neg, inv_mul_lt_iff₀ (exp_pos _)]
      linarith
    have h8 : exp (-(log q ^ β)) * (y + 1) < (1 - E) * (y + 1) := by linarith
    exact lt_of_mul_lt_mul_right h8 (by linarith)
  · have h3 : -(1 / y) + 1 < E := Real.add_one_lt_exp (by simp [hy0.ne'])
    have h4 : 1 / y < exp (-(Tm α X)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (exp_pos _) hy1
    have h5 : exp (-(Tm α X)) ≤ exp (-(log q ^ α)) := Real.exp_le_exp.2 (by linarith)
    linarith

/-! ### Integer points -/

/-- For `y ∈ J` and large `X`, `⌊y⌋` lies in the wide window: `⌊y⌋ > e^{T₋} - 1 ≥ e^{(log q)^α}`
once `L^α ≥ 1/(2 - 2^α)`. -/
lemma floor_mem {α β X q y : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hX : 2 ≤ X)
    (hXq : X < q) (hq : q ≤ 2 * X) (hLα : 1 / (2 - 2 ^ α) ≤ log X ^ α)
    (hy : y ∈ Ioo (exp (Tm α X)) (exp (Tp β X))) :
    (⌊y⌋₊ : ℝ) ∈ {y : ℝ | log q ^ α < log y ∧ log y < log q ^ β ∧ 0 < y} := by
  obtain ⟨(hy0 : 0 < y), -, (h2 : log y < Tp β X)⟩ := mem_J hy
  obtain ⟨(b1 : log q ^ α ≤ 2 ^ α * log X ^ α), -, (b3 : 2 * Tp β X ≤ log q ^ β)⟩ :=
    scale_bounds hα hα1 hβ hX hXq hq
  have hc : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
  have h3 : exp (2 ^ α * log X ^ α) + 1 ≤ exp (2 * log X ^ α) :=
    exp_add_one_le hc (two_rpow_lt hα1) hLα
  have h4 : exp (log q ^ α) ≤ exp (2 ^ α * log X ^ α) := Real.exp_le_exp.2 b1
  have h5 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have h6 : exp (2 * log X ^ α) < y := hy.1
  have hfl : exp (log q ^ α) < (⌊y⌋₊ : ℝ) := by linarith
  have hfl0 : 0 < (⌊y⌋₊ : ℝ) := lt_trans (exp_pos _) hfl
  have hTp : 0 ≤ Tp β X := Tp_nonneg β (by linarith)
  have h7 : log (⌊y⌋₊ : ℝ) ≤ log y := Real.log_le_log hfl0 (Nat.floor_le hy0.le)
  exact ⟨(Real.lt_log_iff_exp_lt hfl0).2 hfl, by linarith, hfl0⟩

end Corollary13

open Theorem12 Corollary13

/-! ### Corollary 1.3 (ii): character sums -/

/-- **Corollary 1.3 (ii) from Theorem 2.1.** -/
theorem corollary_1_3_charSums (h21 : Theorem_2_1) : Corollary_1_3_charSums := by
  intro (α : ℝ) (β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (s : Sample)
  refine of_Zy h21 hα hαβ hβ ?_
  filter_upwards [eventually_ge_atTop 2] with (X : ℝ) (hX : 2 ≤ X) (D : ℤ)
    (hD : D ∈ s.points X)
  obtain ⟨(hq1 : X < (s.conductor D : ℝ)), (hq2 : (s.conductor D : ℝ) ≤ 2 * X)⟩ :=
    conductor_mem hD
  exact iInf₂_mono fun (uv : ℝ × ℝ) (_ : uv ≠ 0) =>
    signChanges_mono (J_subset hα (hαβ.trans hβ) (hα.trans hαβ) hX hq1 hq2)


/-! ### Corollary 1.3 (iii): zeros of Fekete polynomials -/

/-- **Corollary 1.3 (iii) from Theorem 2.1.** -/
theorem corollary_1_3_fekete (h21 : Theorem_2_1) : Corollary_1_3_fekete := by
  intro (α : ℝ) (β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (s : Sample)
  refine of_Zy h21 hα hαβ hβ ?_
  obtain ⟨(X₀ : ℝ), (hX₀ : ∀ X : ℝ, X₀ ≤ X → ∀ D : ℤ, D ∈ s.points X →
    (∀ n : ℕ, s.char D (n + s.conductor D) = s.char D n) ∧ s.char D (s.conductor D) = 0)⟩ :=
    charPeriodic s
  have hTp1 : ∀ᶠ (X : ℝ) in atTop, 1 ≤ Tp β X :=
    ((tendsto_log_rpow (hα.trans hαβ)).atTop_div_const two_pos).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 2, hTp1] with (X : ℝ)
    (hXX₀ : X₀ ≤ X) (hX : 2 ≤ X) (hTp : 1 ≤ Tp β X) (D : ℤ) (hD : D ∈ s.points X)
  obtain ⟨(hper : ∀ n : ℕ, s.char D (n + s.conductor D) = s.char D n),
    (hzero : s.char D (s.conductor D) = 0)⟩ := hX₀ X hXX₀ D hD
  obtain ⟨(hq1 : X < (s.conductor D : ℝ)), (hq2 : (s.conductor D : ℝ) ≤ 2 * X)⟩ :=
    conductor_mem hD
  have hq0 : 0 < s.conductor D := by
    have h : (0 : ℝ) < s.conductor D := by linarith
    exact_mod_cast h
  set χ : ℕ → ℤ := s.char D with hχ
  set q : ℕ := s.conductor D with hq
  set J : Set ℝ := Ioo (exp (Tm α X)) (exp (Tp β X)) with hJ
  set W : Set ℝ :=
    {t : ℝ | exp (-(log (q : ℝ) ^ β)) < 1 - t ∧ 1 - t < exp (-(log (q : ℝ) ^ α))} with hW
  set φ : ℝ → ℝ := fun (y : ℝ) => exp (-(1 / y)) with hφdef
  set F : ℝ → ℝ := fun (t : ℝ) => (fekete χ q).eval t with hF
  have hJpos : ∀ y : ℝ, y ∈ J → 0 < y := fun (y : ℝ) (hy : y ∈ J) => (mem_J hy).1
  have h1 : Zy s α β X D ≤ signChanges (smoothSum χ) J := by
    refine (iInf₂_le ((0 : ℝ), (1 : ℝ)) (by simp)).trans_eq ?_
    congr 1
    funext (y : ℝ)
    simp [hχ]
  have hw : ∀ y : ℝ, y ∈ J → 0 < 1 - exp (-((q : ℝ) / y)) := by
    intro (y : ℝ) (hy : y ∈ J)
    have h : 0 < (q : ℝ) / y := div_pos (by exact_mod_cast hq0) (hJpos y hy)
    have h' : exp (-((q : ℝ) / y)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h2 : signChanges (smoothSum χ) J = signChanges (F ∘ φ) J := by
    rw [← signChanges_mul_pos hw]
    refine signChanges_eqOn fun (y : ℝ) (hy : y ∈ J) => ?_
    rw [feketeIdentity χ q hq0 hper hzero y (hJpos y hy)]
    have hne : 1 - exp (-((q : ℝ) / y)) ≠ 0 := (hw y hy).ne'
    simp only [Function.comp, hF, hφdef]
    field_simp
  have hφ : StrictMonoOn φ J := by
    intro (a : ℝ) (ha : a ∈ J) (b : ℝ) (hb : b ∈ J) (hab : a < b)
    have h : 1 / b < 1 / a := one_div_lt_one_div_of_lt (hJpos a ha) hab
    exact Real.exp_lt_exp.2 (by linarith)
  have h3 : signChanges (F ∘ φ) J ≤ signChanges F W := by
    rw [signChanges_comp_of_strictMonoOn hφ (mapsTo_image φ J) (surjOn_image φ J)]
    exact signChanges_mono (image_subset_iff.2 fun (y : ℝ) (hy : y ∈ J) =>
      fekete_mem hα (hαβ.trans hβ) (hα.trans hαβ) hX hq1 hq2 hTp hy)
  exact h1.trans (h2.le.trans (h3.trans
    (signChanges_le_signChangingZeros _ (feketeWindow_ordConnected _ _))))

/-! ### The sharp sum at integer points -/

/-- **The integer-point variant of Corollary 1.3 (ii) from Theorem 2.1.** -/
theorem corollary_1_3_sharpIntegers (h21 : Theorem_2_1) : Corollary_1_3_sharpIntegers := by
  intro (α : ℝ) (β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (s : Sample)
  refine of_Zy h21 hα hαβ hβ ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_log_rpow hα).eventually_ge_atTop (1 / (2 - 2 ^ α))] with (X : ℝ) (hX : 2 ≤ X)
    (hLα : 1 / (2 - 2 ^ α) ≤ log X ^ α) (D : ℤ) (hD : D ∈ s.points X)
  obtain ⟨(hq1 : X < (s.conductor D : ℝ)), (hq2 : (s.conductor D : ℝ) ≤ 2 * X)⟩ :=
    conductor_mem hD
  have h1 : Zy s α β X D ≤
      signChanges (sharpSum (s.char D)) (Ioo (exp (Tm α X)) (exp (Tp β X))) := by
    refine (iInf₂_le ((1 : ℝ), (0 : ℝ)) (by simp)).trans_eq ?_
    congr 1
    funext (y : ℝ)
    simp
  exact h1.trans (signChanges_le_signChanges_natCast
    (fun (y : ℝ) (_ : y ∈ Ioo (exp (Tm α X)) (exp (Tp β X))) => sharpSum_floor (s.char D) y)
    (fun (y : ℝ) (hy : y ∈ Ioo (exp (Tm α X)) (exp (Tp β X))) =>
      floor_mem hα (hαβ.trans hβ) (hα.trans hαβ) hX hq1 hq2 hLα hy))

end

end LocalSigns
