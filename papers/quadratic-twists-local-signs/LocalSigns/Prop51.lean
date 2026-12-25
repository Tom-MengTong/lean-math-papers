import LocalSigns.Interfaces3c

set_option autoImplicit false

/-!
# Weighted-integral form of Proposition 5.1

The real normalizing factors are simultaneously nonzero with probability tending
to one. Joint convergence of weighted integrals follows by discretizing the
line segment, applying the finite-dimensional limit at the nodes and bounding
the error with the derivative estimate.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace Prop51

/-! ## The first conjunct -/

/-- The first conjunct of `Proposition_5_1`: `LogRatio` with
`ε = 1/2` and `R = 0`, and a union bound over `j`. -/
theorem first (m : ℕ) (A : ArithData m) (hA : A.Hyp) (ρ : Fin m → ℕ → ℂ)
    (hρ : ∀ j : Fin m, IsDirichletInverse (A.lam j) (ρ j)) (C₀ : ℝ) (T : ℝ → ℝ)
    (w : ℝ → ℤ → ℝ) (hT : Admissible T) (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) :
    Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ =>
      ∃ j : Fin m, dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) = 0), w X D) atTop (𝓝 0) := by
  set bad : Fin m → ℝ → ℤ → Prop := fun (j : Fin m) (X : ℝ) (D : ℤ) => ¬ (
        ‖dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
            dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) - 1‖ ≤ 1 / 2 ∧
        ∀ t ∈ Set.Icc (-(0 : ℝ)) 0, ∃ e : ℂ, ‖e‖ ≤ 1 / 2 ∧
          dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
              dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) =
            dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
              dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) *
              Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) -
                ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) + e)) with hbad
  have hlr : ∀ j : Fin m, Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (bad j X), w X D)
      atTop (𝓝 0) := fun j =>
    logRatio_holds m A hA j (ρ j) (hρ j) C₀ 0 T w hT hw (1 / 2) (by norm_num)
  have hsum : Tendsto (fun X : ℝ => ∑ j : Fin m, ∑ D ∈ (auxRange X).filter (bad j X), w X D)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => hlr j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hw] with X hX
    exact Finset.sum_nonneg fun D _ => hX.1 D
  · filter_upwards [hw] with X hX
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun D _ => ?_
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hjbad : bad j X D := by
        rw [hbad]
        intro hc
        have := hc.1
        rw [hj, mul_zero, zero_sub, norm_neg, norm_one] at this
        norm_num at this
      calc w X D = if bad j X D then w X D else 0 := by
            rw [ite_eq_left_iff.mpr (fun h => absurd hjbad h)]
        _ ≤ ∑ j' : Fin m, if bad j' X D then w X D else 0 :=
          Finset.single_le_sum (f := fun j' : Fin m => if bad j' X D then w X D else 0)
            (fun j' _ => by split_ifs <;> simp [hX.1 D]) (Finset.mem_univ j)
    · exact Finset.sum_nonneg fun j' _ => by split_ifs <;> simp [hX.1 D]

/-! ## The cutoff -/

/-- For every `r`, eventually `Y^r ≤ X^{1/2}` with `Y = cutoffY X`. -/
lemma cutoffY_pow_le (r : ℕ) : ∀ᶠ X in atTop, ((cutoffY X : ℕ) : ℝ) ^ r ≤ X ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (4 * (r : ℝ) ^ 2 + 1)))] with X hX
  have hX1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hX
  have hX0 : 0 < X := lt_trans one_pos hX1
  have hL : Real.exp (4 * (r : ℝ) ^ 2 + 1) ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp (4 * (r : ℝ) ^ 2 + 1))]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hLpos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLL : 4 * (r : ℝ) ^ 2 + 1 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp (4 * (r : ℝ) ^ 2 + 1)]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hs : 2 * (r : ℝ) ≤ Real.sqrt (Real.log (Real.log X)) := by
    rw [show 2 * (r : ℝ) = Real.sqrt ((2 * (r : ℝ)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspos : 0 < Real.sqrt (Real.log (Real.log X)) :=
    Real.sqrt_pos.mpr (by nlinarith)
  set E : ℝ := Real.exp (Real.log X / Real.sqrt (Real.log (Real.log X))) with hE
  have hY : ((cutoffY X : ℕ) : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
  calc ((cutoffY X : ℕ) : ℝ) ^ r ≤ E ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hY r
    _ = Real.exp (r * (Real.log X / Real.sqrt (Real.log (Real.log X)))) := by
        rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log X * (1 / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', div_le_iff₀ hspos]
        nlinarith
    _ = X ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hX0]

/-! ## The paths `t ↦ G_{j,X}(1+it)` -/

/-- `∂_t G_{j,X}(1+it) = ∑_{p ≤ Y} b_j(p) ∂_t h_p(1+it) χ_D(p)`. -/
def pathDeriv {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) (t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime,
    A.b j p 1 * hcoefDeriv a p t * (kronecker D p : ℂ)

/-- `G_{j,X}(1) = 0`, since `h_p(1) = 0`. -/
lemma primeSumG_path_zero {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) :
    primeSumG A j Y a D (1 + ((0 : ℝ) : ℂ) * I) = 0 := by
  unfold primeSumG hcoef
  simp

lemma hasDerivAt_path {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => primeSumG A j Y a D (1 + (s : ℂ) * I))
      (pathDeriv A j Y a D t) t := by
  unfold primeSumG pathDeriv
  apply HasDerivAt.fun_sum
  intro p hp
  have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
  exact ((derivSecondMoment.1 a p t hp0).const_mul (A.b j p 1)).mul_const _

lemma continuous_path {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) :
    Continuous (fun s : ℝ => primeSumG A j Y a D (1 + (s : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_path A j Y a D t).continuousAt

lemma continuous_pathDeriv {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) :
    Continuous (pathDeriv A j Y a D) := by
  unfold pathDeriv hcoefDeriv
  refine continuous_finsetSum _ fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  refine (continuous_const.mul ?_).mul continuous_const
  refine continuous_const.mul ?_
  exact Continuous.const_cpow (by fun_prop) (Or.inl hp0)

/-! ## Averages, Markov's inequality, union bounds -/

/-- The finite average commutes with the integral over `[-R, R]`; the bound is only needed on
`[-R, R]` (compare `LogRatio.sum_integral_le`). -/
lemma sum_integral_le (S : Finset ℤ) (w : ℤ → ℝ) (g : ℤ → ℝ → ℝ)
    (hg : ∀ D : ℤ, Continuous (g D)) (R B : ℝ) (hR : 0 ≤ R)
    (hB : ∀ t ∈ Icc (-R) R, ∑ D ∈ S, w D * g D t ≤ B) :
    ∑ D ∈ S, w D * ∫ t in (-R)..R, g D t ≤ 2 * R * B := by
  have h1 : ∑ D ∈ S, w D * ∫ t in (-R)..R, g D t = ∫ t in (-R)..R, ∑ D ∈ S, w D * g D t := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun D _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro D _
      exact (continuous_const.mul (hg D)).intervalIntegrable _ _
  rw [h1]
  calc ∫ t in (-R)..R, ∑ D ∈ S, w D * g D t ≤ ∫ _t in (-R)..R, B := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact (continuous_finsetSum _ fun D _ =>
            (continuous_const.mul (hg D))).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro t ht
          exact hB t ht
    _ = 2 * R * B := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Markov's inequality for `∫_{-R}^{R} |∂_t G_{j,X}|²`, from a bound on the second moment of
`∂_t G_{j,X}(1+it)` on `[-R, R]`: `P(∫ |∂_t G|² > M) ≤ 2RC/M`. -/
lemma markov_path {m : ℕ} (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (S : Finset ℤ)
    (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D) (R C M : ℝ) (hR : 0 ≤ R) (hM : 0 < M)
    (hC : ∀ t ∈ Icc (-R) R, ∑ D ∈ S, w D * ‖pathDeriv A j Y a D t‖ ^ (2 : ℕ) ≤ C) :
    ∑ D ∈ S.filter (fun D : ℤ => M < ∫ t in (-R)..R, ‖pathDeriv A j Y a D t‖ ^ (2 : ℕ)), w D ≤
      2 * R * C / M := by
  refine (LogRatio.markov S w hw
    (fun D : ℤ => ∫ t in (-R)..R, ‖pathDeriv A j Y a D t‖ ^ (2 : ℕ))
    (fun D : ℤ => intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity))
    M hM).trans ?_
  refine div_le_div_of_nonneg_right ?_ hM.le
  exact sum_integral_le S w _
    (fun D : ℤ => (continuous_pathDeriv A j Y a D).norm.pow 2) R C hR hC

/-- A union bound for finite weights over two finite families of events. -/
lemma union_bound {ι : Type} [Fintype ι] (S : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D)
    (P : ℤ → Prop) [DecidablePred P] (Q Q' : ι → ℤ → Prop) [∀ i : ι, DecidablePred (Q i)]
    [∀ i : ι, DecidablePred (Q' i)]
    (h : ∀ D ∈ S, P D → (∃ i : ι, Q i D) ∨ (∃ i : ι, Q' i D)) :
    ∑ D ∈ S.filter P, w D ≤
      ∑ i : ι, ∑ D ∈ S.filter (Q i), w D + ∑ i : ι, ∑ D ∈ S.filter (Q' i), w D := by
  have e1 : ∑ i : ι, ∑ D ∈ S.filter (Q i), w D =
      ∑ D ∈ S, ∑ i : ι, (if Q i D then w D else 0) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have e2 : ∑ i : ι, ∑ D ∈ S.filter (Q' i), w D =
      ∑ D ∈ S, ∑ i : ι, (if Q' i D then w D else 0) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun D hD => ?_
  have n1 : ∀ i : ι, 0 ≤ (if Q i D then w D else 0) := fun i => by
    split_ifs
    · exact hw D
    · exact le_rfl
  have n2 : ∀ i : ι, 0 ≤ (if Q' i D then w D else 0) := fun i => by
    split_ifs
    · exact hw D
    · exact le_rfl
  have s1 := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ => n1 i
  have s2 := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ => n2 i
  split_ifs with hP
  · rcases h D hD hP with ⟨i, hi⟩ | ⟨i, hi⟩
    · have : w D ≤ ∑ i : ι, (if Q i D then w D else 0) := by
        calc w D = (if Q i D then w D else 0) := by rw [ite_eq_left hi]
          _ ≤ _ := Finset.single_le_sum (f := fun i : ι => if Q i D then w D else 0)
              (fun i _ => n1 i) (Finset.mem_univ i)
      linarith
    · have : w D ≤ ∑ i : ι, (if Q' i D then w D else 0) := by
        calc w D = (if Q' i D then w D else 0) := by rw [ite_eq_left hi]
          _ ≤ _ := Finset.single_le_sum (f := fun i : ι => if Q' i D then w D else 0)
              (fun i _ => n2 i) (Finset.mem_univ i)
      linarith
  · linarith

/-! ## Removing the error factor of `LogRatio` -/

/-- If `R = DB · exp(F - (κ/2) log z + e)` with `|DB - 1|, |e| ≤ ε' ≤ 1` and `z ≠ 0`, then
`|R - z^{-κ/2} e^F| ≤ 5 ε' |z^{-κ/2}| |e^F|`. -/
lemma pointwise_bound (Rv DB F e z : ℂ) (hz : z ≠ 0) (κ ε' : ℝ) (hε' : ε' ≤ 1)
    (hDB : ‖DB - 1‖ ≤ ε') (he : ‖e‖ ≤ ε')
    (hRv : Rv = DB * Complex.exp (F - ((κ / 2 : ℝ) : ℂ) * Complex.log z + e)) :
    ‖Rv - z ^ ((-(κ / 2) : ℝ) : ℂ) * Complex.exp F‖ ≤
      5 * ε' * (‖z ^ ((-(κ / 2) : ℝ) : ℂ)‖ * ‖Complex.exp F‖) := by
  have hcp : z ^ ((-(κ / 2) : ℝ) : ℂ) = Complex.exp (-(((κ / 2 : ℝ) : ℂ) * Complex.log z)) := by
    rw [Complex.cpow_def_of_ne_zero hz]
    congr 1
    push_cast
    ring
  have hsplit : Rv - z ^ ((-(κ / 2) : ℝ) : ℂ) * Complex.exp F =
      (z ^ ((-(κ / 2) : ℝ) : ℂ) * Complex.exp F) * (DB * Complex.exp e - 1) := by
    rw [hRv, hcp, sub_eq_add_neg F, Complex.exp_add, Complex.exp_add]
    ring
  have hε0 : 0 ≤ ε' := (norm_nonneg _).trans he
  have hexp1 : ‖Complex.exp e - 1‖ ≤ 2 * ‖e‖ := Complex.norm_exp_sub_one_le (he.trans hε')
  have hexp : ‖Complex.exp e‖ ≤ 3 := by
    calc ‖Complex.exp e‖ = ‖(Complex.exp e - 1) + 1‖ := by ring_nf
      _ ≤ ‖Complex.exp e - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith
  have hfac : ‖DB * Complex.exp e - 1‖ ≤ 5 * ε' := by
    have heq : DB * Complex.exp e - 1 = (DB - 1) * Complex.exp e + (Complex.exp e - 1) := by
      ring
    rw [heq]
    calc ‖(DB - 1) * Complex.exp e + (Complex.exp e - 1)‖
        ≤ ‖DB - 1‖ * ‖Complex.exp e‖ + ‖Complex.exp e - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ε' * 3 + 2 * ε' := by
          refine add_le_add (mul_le_mul hDB hexp (norm_nonneg _) hε0) ?_
          linarith
      _ = 5 * ε' := by ring
  rw [hsplit, norm_mul, norm_mul]
  calc ‖z ^ ((-(κ / 2) : ℝ) : ℂ)‖ * ‖Complex.exp F‖ * ‖DB * Complex.exp e - 1‖
      ≤ ‖z ^ ((-(κ / 2) : ℝ) : ℂ)‖ * ‖Complex.exp F‖ * (5 * ε') :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 5 * ε' * (‖z ^ ((-(κ / 2) : ℝ) : ℂ)‖ * ‖Complex.exp F‖) := by ring

/-- `‖e^F‖ ≤ e^B` for `‖F‖ ≤ B`. -/
lemma norm_cexp_le_of_norm_le (F : ℂ) (B : ℝ) (hF : ‖F‖ ≤ B) :
    ‖Complex.exp F‖ ≤ Real.exp B := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm F).trans hF)

/-- The integral of the difference: if `|g_X - g₀| ≤ η`, `|g₀| ≤ H`, `|P| ≤ K`, `|F| ≤ B` and
`|R - P e^F| ≤ 5 ε' K e^B` on `[-R, R]`, then
`|∫ g_X R - ∫ g₀ P e^F| ≤ 2R (η K e^B (1 + 5ε') + H · 5ε' K e^B)`. -/
lemma coord_bound (R : ℝ) (hR : 0 < R) (gX g0 Rv F P : ℝ → ℂ) (η H K B ε' : ℝ)
    (hgX : ContinuousOn gX (Icc (-R) R)) (hg0 : ContinuousOn g0 (Icc (-R) R))
    (hRv : ContinuousOn Rv (Icc (-R) R)) (hF : ContinuousOn F (Icc (-R) R))
    (hP : ContinuousOn P (Icc (-R) R))
    (hη : ∀ t ∈ Icc (-R) R, ‖gX t - g0 t‖ ≤ η) (hH : ∀ t ∈ Icc (-R) R, ‖g0 t‖ ≤ H)
    (hK : ∀ t ∈ Icc (-R) R, ‖P t‖ ≤ K) (hB : ∀ t ∈ Icc (-R) R, ‖F t‖ ≤ B)
    (hpt : ∀ t ∈ Icc (-R) R, ‖Rv t - P t * Complex.exp (F t)‖ ≤ 5 * ε' * (K * Real.exp B)) :
    ‖(∫ t in (-R)..R, gX t * Rv t) - ∫ t in (-R)..R, g0 t * (P t * Complex.exp (F t))‖ ≤
      2 * R * (η * (K * Real.exp B * (1 + 5 * ε')) + H * (5 * ε' * (K * Real.exp B))) := by
  have hle : -R ≤ R := by linarith
  have hi1 : IntervalIntegrable (fun t : ℝ => gX t * Rv t) volume (-R) R :=
    (hgX.mul hRv).intervalIntegrable_of_Icc hle
  have hi2 : IntervalIntegrable (fun t : ℝ => g0 t * (P t * Complex.exp (F t))) volume (-R) R :=
    (hg0.mul (hP.mul hF.cexp)).intervalIntegrable_of_Icc hle
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
    (C := η * (K * Real.exp B * (1 + 5 * ε')) + H * (5 * ε' * (K * Real.exp B)))
    (f := fun t : ℝ => gX t * Rv t - g0 t * (P t * Complex.exp (F t))) ?_
  · rw [show |R - -R| = 2 * R by rw [abs_of_pos (by linarith)]; ring] at hb
    linarith
  intro t ht
  rw [uIoc_of_le hle] at ht
  have htI : t ∈ Icc (-R) R := Ioc_subset_Icc_self ht
  have hPe : ‖P t * Complex.exp (F t)‖ ≤ K * Real.exp B := by
    rw [norm_mul]
    exact mul_le_mul (hK t htI) (norm_cexp_le_of_norm_le (F t) B (hB t htI)) (norm_nonneg _)
      ((norm_nonneg _).trans (hK t htI))
  have hRvb : ‖Rv t‖ ≤ K * Real.exp B * (1 + 5 * ε') := by
    calc ‖Rv t‖ = ‖P t * Complex.exp (F t) + (Rv t - P t * Complex.exp (F t))‖ := by ring_nf
      _ ≤ ‖P t * Complex.exp (F t)‖ + ‖Rv t - P t * Complex.exp (F t)‖ := norm_add_le _ _
      _ ≤ K * Real.exp B + 5 * ε' * (K * Real.exp B) := add_le_add hPe (hpt t htI)
      _ = K * Real.exp B * (1 + 5 * ε') := by ring
  have heq : gX t * Rv t - g0 t * (P t * Complex.exp (F t)) =
      (gX t - g0 t) * Rv t + g0 t * (Rv t - P t * Complex.exp (F t)) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul (hη t htI) hRvb (norm_nonneg _) ((norm_nonneg _).trans (hη t htI)))
    (mul_le_mul (hH t htI) (hpt t htI) (norm_nonneg _) ((norm_nonneg _).trans (hH t htI)))

/-! ## The vectors -/

/-- The integrand of the limit, `g₀(t) (1+it)^{-κ/2} e^v`. -/
def cl {m n : ℕ} (A : ArithData m) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ) (k : Fin n)
    (t : ℝ) (v : ℂ) : ℂ :=
  g₀ k t * ((1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ) * Complex.exp v)

/-- The arithmetic vector `U_X = (∫_{-R}^{R} g_{X,k} R_{j_k}(1+it) dt)_k`. -/
def Uvec {m n : ℕ} (A : ArithData m) (ρ : Fin m → ℕ → ℂ) (T : ℝ → ℝ) (R : ℝ)
    (js : Fin n → Fin m) (g : ℝ → Fin n → ℝ → ℂ) (X : ℝ) (D : ℤ) (k : Fin n) : ℂ :=
  ∫ t in (-R)..R, g X k t *
    (dirPoly (cutoffY X) (A.lam (js k)) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
      dirPoly (cutoffY X) (ρ (js k)) D ((1 / T X : ℝ) : ℂ))

/-- The Riemann sums `V_{N,X}`, with `N + 1` points, of
`∫_{-R}^{R} g₀(t) (1+it)^{-κ/2} e^{G_{j_k,X}(1+it)} dt`. -/
def Vvec {m n : ℕ} (A : ArithData m) (T : ℝ → ℝ) (R : ℝ) (js : Fin n → Fin m)
    (g₀ : Fin n → ℝ → ℂ) (N : ℕ) (X : ℝ) (D : ℤ) (k : Fin n) : ℂ :=
  riemannSum R (N + 1) (fun t : ℝ =>
    cl A js g₀ k t (primeSumG A (js k) (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I)))

/-- The Riemann sums, with `N + 1` points, of the limit. -/
def VLvec {m n : ℕ} (A : ArithData m) {Ω : Type} (G : Fin m → ℂ → Ω → ℂ) (R : ℝ)
    (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ) (N : ℕ) (x : Ω) (k : Fin n) : ℂ :=
  riemannSum R (N + 1) (fun t : ℝ => cl A js g₀ k t (G (js k) (1 + (t : ℂ) * I) x))

/-- The limit vector. -/
def Zvec {m n : ℕ} (A : ArithData m) {Ω : Type} (G : Fin m → ℂ → Ω → ℂ) (R : ℝ)
    (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ) (x : Ω) (k : Fin n) : ℂ :=
  ∫ t in (-R)..R, cl A js g₀ k t (G (js k) (1 + (t : ℂ) * I) x)

/-- `t ↦ (1+it)^c` is continuous (`1 + it` lies in the slit plane). -/
lemma continuous_linePow (c : ℂ) : Continuous (fun t : ℝ => (1 + (t : ℂ) * I) ^ c) :=
  Continuous.cpow (by fun_prop) continuous_const
    (fun t : ℝ => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))

lemma line_ne_zero (t : ℝ) : (1 + (t : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-! ## Riemann sums along the paths -/

/-- `RiemannSumConv` part 2 for the paths `F(t) = G_{j,X}(1+it)` (with `F(0) = 0` and the
derivative `pathDeriv`) and the weight `g₀ P`. -/
lemma riemann_bound (R : ℝ) (hR : 0 < R) (g0 P : ℝ → ℂ) (hg0 : ContinuousOn g0 (Icc (-R) R))
    (hP : ContinuousOn P (Icc (-R) R)) (M ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (m : ℕ) (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ)
      (D : ℤ), (∫ t in (-R)..R, ‖pathDeriv A j Y a D t‖ ^ (2 : ℕ)) ≤ M →
      ‖(∫ t in (-R)..R, g0 t * (P t * Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I)))) -
          riemannSum R N (fun t : ℝ =>
            g0 t * (P t * Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I))))‖ ≤ ε ∧
        ∀ t ∈ Icc (-R) R, ‖primeSumG A j Y a D (1 + (t : ℂ) * I)‖ ≤ Real.sqrt (2 * R * M) := by
  obtain ⟨N₀, hN₀⟩ := riemannSumConv.2 R (fun t : ℝ => g0 t * P t) hR (hg0.mul hP) M ε hε
  refine ⟨N₀, fun N hN m A j Y a D hM => ?_⟩
  have key := hN₀ N hN (fun t : ℝ => primeSumG A j Y a D (1 + (t : ℂ) * I))
    (pathDeriv A j Y a D) (primeSumG_path_zero A j Y a D)
    (fun t _ => hasDerivAt_path A j Y a D t) (continuous_pathDeriv A j Y a D).continuousOn hM
  have hfun : (fun t : ℝ => g0 t * P t * Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I))) =
      (fun t : ℝ => g0 t * (P t * Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I)))) := by
    funext t
    ring
  rw [← hfun]
  exact key

/-! ## The good event of `LogRatio` -/

/-- The good event of `LogRatio` for the index `j`, at `X` and `D`. -/
def LRgood {m : ℕ} (A : ArithData m) (j : Fin m) (ρ : ℕ → ℂ) (T : ℝ → ℝ) (R ε X : ℝ)
    (D : ℤ) : Prop :=
  ‖dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
      dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) - 1‖ ≤ ε ∧
    ∀ t ∈ Icc (-R) R, ∃ e : ℂ, ‖e‖ ≤ ε ∧
      dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
          dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) =
        dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
          dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) *
          Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) -
            ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) + e)

/-- `LogRatio`, with its good event written as `LRgood`. -/
lemma logRatio_good (m : ℕ) (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (C₀ R : ℝ) (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ)
    (hT : Admissible T) (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ LRgood A j ρ T R ε X D),
      w X D) atTop (𝓝 0) := by
  have h := logRatio_holds m A hA j ρ hρ C₀ R T w hT hw ε hε
  convert h using 4
  exact Iff.rfl

/-- One coordinate on the good events: `|U_{X,k} - V_{N,X,k}| < ε`. -/
lemma coord_lt {m : ℕ} (A : ArithData m) (j : Fin m) (ρj : ℕ → ℂ) (T : ℝ → ℝ) (R : ℝ)
    (hR : 0 < R) (X : ℝ) (D : ℤ) (gX g0 : ℝ → ℂ) (N : ℕ) (η H K M ε' ε : ℝ)
    (hgX : ContinuousOn gX (Icc (-R) R)) (hg0 : ContinuousOn g0 (Icc (-R) R))
    (hη : ∀ t ∈ Icc (-R) R, ‖gX t - g0 t‖ ≤ η) (hH : ∀ t ∈ Icc (-R) R, ‖g0 t‖ ≤ H)
    (hK : ∀ t ∈ Icc (-R) R, ‖(1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ)‖ ≤ K)
    (hε'1 : ε' ≤ 1)
    (hRS : ‖(∫ t in (-R)..R, g0 t * ((1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
        Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I)))) -
      riemannSum R N (fun t : ℝ => g0 t * ((1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
        Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I))))‖ ≤ ε / 4)
    (hFB : ∀ t ∈ Icc (-R) R,
      ‖primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I)‖ ≤ Real.sqrt (2 * R * M))
    (hgood : LRgood A j ρj T R ε' X D)
    (hsmall : 2 * R * (η * (K * Real.exp (Real.sqrt (2 * R * M)) * (1 + 5 * ε')) +
      H * (5 * ε' * (K * Real.exp (Real.sqrt (2 * R * M))))) ≤ ε / 2)
    (hε : 0 < ε) :
    ‖(∫ t in (-R)..R, gX t *
        (dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
          dirPoly (cutoffY X) ρj D ((1 / T X : ℝ) : ℂ))) -
      riemannSum R N (fun t : ℝ => g0 t * ((1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
        Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I))))‖ < ε := by
  set B : ℝ := Real.sqrt (2 * R * M) with hBdef
  have hpt : ∀ t ∈ Icc (-R) R,
      ‖dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
          dirPoly (cutoffY X) ρj D ((1 / T X : ℝ) : ℂ) -
        (1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
          Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I))‖ ≤
        5 * ε' * (K * Real.exp B) := by
    intro t ht
    obtain ⟨e, he, hRv⟩ := hgood.2 t ht
    refine (pointwise_bound _ _ _ e _ (line_ne_zero t) (A.κ j) ε' hε'1 hgood.1 he hRv).trans ?_
    have hε0 : 0 ≤ ε' := (norm_nonneg _).trans he
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (hK t ht) (norm_cexp_le_of_norm_le _ B (hFB t ht)) (norm_nonneg _)
      ((norm_nonneg _).trans (hK t ht))
  have h1 := coord_bound R hR gX g0
    (fun t : ℝ => dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
      dirPoly (cutoffY X) ρj D ((1 / T X : ℝ) : ℂ))
    (fun t : ℝ => primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I))
    (fun t : ℝ => (1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ)) η H K B ε' hgX hg0
    ((LogRatio.continuous_dirPoly_line _ _ D _).mul continuous_const).continuousOn
    (continuous_path A j (cutoffY X) (1 / T X) D).continuousOn
    (continuous_linePow _).continuousOn hη hH hK hFB hpt
  calc _ ≤ ‖(∫ t in (-R)..R, gX t *
        (dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
          dirPoly (cutoffY X) ρj D ((1 / T X : ℝ) : ℂ))) -
        ∫ t in (-R)..R, g0 t * ((1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
          Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I)))‖ +
      ‖(∫ t in (-R)..R, g0 t * ((1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
        Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I)))) -
      riemannSum R N (fun t : ℝ => g0 t * ((1 + (t : ℂ) * I) ^ ((-(A.κ j / 2) : ℝ) : ℂ) *
        Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I))))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 4 := add_le_add (h1.trans hsmall) hRS
    _ < ε := by linarith

/-! ## The approximation estimate -/

/-- Steps 1–3 of the route: for every `ε, δ > 0` there is `N₀` such that for `N ≥ N₀`,
eventually `P(ε ≤ ‖U_X - V_{N,X}‖) ≤ δ`, where `U_X` is the arithmetic vector and `V_{N,X}`
the Riemann sums with `N + 1` points of `∫ g₀ (1+it)^{-κ/2} e^{G_{j,X}}`. The bad events are
`∫ |∂_t G_{j_k,X}|² > M` (Markov, with `DerivSecondMoment`) and the complements of the good
events of `LogRatio`. -/
theorem estimate (m : ℕ) (A : ArithData m) (hA : A.Hyp) (ρ : Fin m → ℕ → ℂ)
    (hρ : ∀ j : Fin m, IsDirichletInverse (A.lam j) (ρ j)) (C₀ : ℝ) (T : ℝ → ℝ)
    (w : ℝ → ℤ → ℝ) (hT : Admissible T) (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X))
    (R : ℝ) (hR : 0 < R) (n : ℕ) (js : Fin n → Fin m) (g : ℝ → Fin n → ℝ → ℂ)
    (g₀ : Fin n → ℝ → ℂ) (hg₀ : ∀ k : Fin n, ContinuousOn (g₀ k) (Icc (-R) R))
    (hg : ∀ᶠ X in atTop, ∀ k : Fin n, ContinuousOn (g X k) (Icc (-R) R))
    (hgu : ∀ k : Fin n, TendstoUniformlyOn (fun X : ℝ => g X k) (g₀ k) atTop (Icc (-R) R)) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ᶠ X in atTop,
      auxProb (w X) X {x : ℤ | ε ≤ ‖Uvec A ρ T R js g X x - Vvec A T R js g₀ N X x‖} ≤
        ENNReal.ofReal δ := by
  intro ε hε δ hδ
  -- uniform bounds on `[-R, R]`
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ k : Fin n, ∀ t ∈ Icc (-R) R, ‖g₀ k t‖ ≤ H := by
    obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_pi.mpr hg₀ :
        ContinuousOn (fun t : ℝ => fun k : Fin n => g₀ k t) (Icc (-R) R))
    exact ⟨H, fun k t ht => (norm_le_pi_norm (fun k : Fin n => g₀ k t) k).trans (hH t ht)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ k : Fin n, ∀ t ∈ Icc (-R) R,
      ‖(1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ)‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_pi fun k : Fin n =>
        continuous_linePow ((-(A.κ (js k) / 2) : ℝ) : ℂ)).continuousOn (s := Icc (-R) R))
    exact ⟨K, fun k t ht => (norm_le_pi_norm (fun k : Fin n =>
      (1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ)) k).trans (hK t ht)⟩
  have hH'pos : 0 < |H| + 1 := by positivity
  have hK'pos : 0 < |K| + 1 := by positivity
  have hH'b : ∀ k : Fin n, ∀ t ∈ Icc (-R) R, ‖g₀ k t‖ ≤ |H| + 1 :=
    fun k t ht => (hH k t ht).trans (by linarith [le_abs_self H])
  have hK'b : ∀ k : Fin n, ∀ t ∈ Icc (-R) R,
      ‖(1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ)‖ ≤ |K| + 1 :=
    fun k t ht => (hK k t ht).trans (by linarith [le_abs_self K])
  -- second moments of the derivatives (`DerivSecondMoment`)
  have hmom : ∀ k : Fin n, ∃ C : ℝ, ∀ᶠ X in atTop, ∀ t ∈ Icc (-R) R,
      ∑ D ∈ auxRange X, w X D * ‖pathDeriv A (js k) (cutoffY X) (1 / T X) D t‖ ^ (2 : ℕ) ≤ C :=
    fun k => derivSecondMoment.2 m A hA (js k) C₀ R (fun X : ℝ => 1 / T X) cutoffY w hw
      (Transform.inv_T_tendsto hT) (cutoffY_pow_le 4)
  choose C hC using hmom
  have hSC0 : 0 ≤ ∑ k : Fin n, |C k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  -- the constants: first `M`, then `ε'` and `η`
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 4 * R * (∑ k : Fin n, |C k| + 1) / δ := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMdef]; positivity
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (|K| + 1) * Real.exp (Real.sqrt (2 * R * M)) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hEdef]; positivity
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min 1 (ε / (40 * R * (|H| + 1) * E)) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε'def]; exact lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := by rw [hε'def]; exact min_le_left _ _
  have hε'2 : ε' ≤ ε / (40 * R * (|H| + 1) * E) := by rw [hε'def]; exact min_le_right _ _
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (48 * R * E) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hsmall : 2 * R * (η * ((|K| + 1) * Real.exp (Real.sqrt (2 * R * M)) * (1 + 5 * ε')) +
      (|H| + 1) * (5 * ε' * ((|K| + 1) * Real.exp (Real.sqrt (2 * R * M))))) ≤ ε / 2 := by
    rw [← hEdef]
    have h1 : η * (E * (1 + 5 * ε')) ≤ η * (E * 6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hEpos.le) hηpos.le
    have h2 : (|H| + 1) * (5 * ε' * E) ≤ (|H| + 1) * (5 * (ε / (40 * R * (|H| + 1) * E)) * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hEpos.le) hH'pos.le
    have h3 : 2 * R * (η * (E * 6) + (|H| + 1) * (5 * (ε / (40 * R * (|H| + 1) * E)) * E)) =
        ε / 2 := by
      rw [hηdef]
      field_simp
      ring
    calc _ ≤ 2 * R * (η * (E * 6) + (|H| + 1) * (5 * (ε / (40 * R * (|H| + 1) * E)) * E)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = ε / 2 := h3
  -- Riemann sums along the paths (`RiemannSumConv`, part 2)
  have hRB := fun k : Fin n => riemann_bound R hR (g₀ k)
    (fun t : ℝ => (1 + (t : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ)) (hg₀ k)
    (continuous_linePow _).continuousOn M (ε / 4) (by positivity)
  choose N₀ hN₀ using hRB
  refine ⟨∑ k : Fin n, N₀ k, fun N hN => ?_⟩
  -- the events of `LogRatio`
  have hLR := fun k : Fin n =>
    logRatio_good m A hA (js k) (ρ (js k)) (hρ (js k)) C₀ R T w hT hw ε' hε'pos
  have hLRsum : ∀ᶠ X in atTop, ∑ k : Fin n, ∑ D ∈ (auxRange X).filter
      (fun D : ℤ => ¬ LRgood A (js k) (ρ (js k)) T R ε' X D), w X D < δ / 2 := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun k _ => hLR k
    simp only [Finset.sum_const_zero] at h
    exact h.eventually_lt_const (by positivity)
  -- uniform convergence of the weights
  have hU : ∀ k : Fin n, ∀ᶠ X in atTop, ∀ t ∈ Icc (-R) R, ‖g X k t - g₀ k t‖ ≤ η := by
    intro k
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgu k) η hηpos] with X hX t ht
    have h := hX t ht
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  filter_upwards [hw, eventually_all.mpr hC, hg, eventually_all.mpr hU, hLRsum]
    with X hX hCX hgX hUX hLRX
  rw [(auxProbBridge X (w X) hX.1 hX.2.2.1).1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkey : ∀ D ∈ auxRange X,
      D ∈ {x : ℤ | ε ≤ ‖Uvec A ρ T R js g X x - Vvec A T R js g₀ N X x‖} →
      (∃ k : Fin n, M < ∫ t in (-R)..R, ‖pathDeriv A (js k) (cutoffY X) (1 / T X) D t‖ ^ (2 : ℕ))
        ∨ (∃ k : Fin n, ¬ LRgood A (js k) (ρ (js k)) T R ε' X D) := by
    intro D _ hD
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hlt : ‖Uvec A ρ T R js g X D - Vvec A T R js g₀ N X D‖ < ε := by
      rw [pi_norm_lt_iff hε]
      intro k
      have hMk : (∫ t in (-R)..R, ‖pathDeriv A (js k) (cutoffY X) (1 / T X) D t‖ ^ (2 : ℕ)) ≤ M :=
        not_lt.mp (h1 k)
      have hgood : LRgood A (js k) (ρ (js k)) T R ε' X D := not_not.mp (h2 k)
      have hNk : N₀ k ≤ N + 1 :=
        (Finset.single_le_sum (f := N₀) (fun k _ => Nat.zero_le _) (Finset.mem_univ k)).trans
          (hN.trans (Nat.le_succ N))
      obtain ⟨hRS, hFB⟩ := hN₀ k (N + 1) hNk m A (js k) (cutoffY X) (1 / T X) D hMk
      exact coord_lt A (js k) (ρ (js k)) T R hR X D (g X k) (g₀ k) (N + 1) η (|H| + 1) (|K| + 1)
        M ε' ε (hgX k) (hg₀ k) (hUX k) (hH'b k) (hK'b k) hε'1 hRS hFB hgood hsmall hε
    exact absurd hD (not_le.mpr hlt)
  refine (union_bound (auxRange X) (w X) hX.1 _ _ _ hkey).trans ?_
  have hM1 : ∑ k : Fin n, ∑ D ∈ (auxRange X).filter (fun D : ℤ =>
      M < ∫ t in (-R)..R, ‖pathDeriv A (js k) (cutoffY X) (1 / T X) D t‖ ^ (2 : ℕ)), w X D ≤
      δ / 2 := by
    calc _ ≤ ∑ k : Fin n, 2 * R * |C k| / M := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (markov_path A (js k) (cutoffY X) (1 / T X) (auxRange X) (w X) hX.1 R (C k) M
            hR.le hMpos (hCX k)).trans ?_
          refine div_le_div_of_nonneg_right ?_ hMpos.le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = 2 * R * (∑ k : Fin n, |C k|) / M := by
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ δ / 2 := by
          rw [div_le_iff₀ hMpos, hMdef]
          rw [show δ / 2 * (4 * R * (∑ k : Fin n, |C k| + 1) / δ) =
            2 * R * (∑ k : Fin n, |C k| + 1) by field_simp; ring]
          nlinarith
  linarith

/-! ## The nodes: `NodeCLT` and continuous mapping -/

/-- The `i`-th node `-R + 2Ri/(N+1)` of the Riemann sums with `N + 1` points. -/
def node (R : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  -R + 2 * R * ((i : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)

/-- The Riemann-sum vector as a function of the `n (N + 1)` node values, indexed through
`finProdFinEquiv`. -/
def rsMap {m n : ℕ} (A : ArithData m) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ) (R : ℝ)
    (N : ℕ) (v : Fin (n * (N + 1)) → ℂ) (k : Fin n) : ℂ :=
  ((2 * R / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
    ∑ i : Fin (N + 1), cl A js g₀ k (node R N i) (v (finProdFinEquiv (k, i)))

lemma continuous_rsMap {m n : ℕ} (A : ArithData m) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ)
    (R : ℝ) (N : ℕ) : Continuous (rsMap A js g₀ R N) := by
  unfold rsMap cl
  refine continuous_pi fun k => continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact continuous_const.mul (continuous_const.mul
    (Complex.continuous_exp.comp (continuous_apply _)))

lemma riemannSum_succ (R : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    riemannSum R (N + 1) f =
      ((2 * R / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ i : Fin (N + 1), f (node R N i) := by
  unfold riemannSum node
  rw [Finset.sum_range (fun i : ℕ => f (-R + 2 * R * (i : ℝ) / ((N + 1 : ℕ) : ℝ)))]

/-- For each `N`, `V_{N,X} → VL_N` in distribution: `NodeCLT` at the `n (N + 1)` nodes, the
continuous map `rsMap`, and `noiseG = G` almost surely at the finitely many nodes. -/
theorem nodes (hnode : NodeCLT) (m : ℕ) (A : ArithData m) (hA : A.Hyp) (C₀ : ℝ) (T : ℝ → ℝ)
    (w : ℝ → ℤ → ℝ) (hT : Admissible T) (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X))
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (hWn : IsWhiteNoise μ (2 * m) Wn)
    (G : Fin m → ℂ → Ω → ℂ)
    (hGv : ∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG A.isReal Wn j z)
    (R : ℝ) (n : ℕ) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ) (N : ℕ) :
    TendstoInDistribution (Vvec A T R js g₀ N) atTop (VLvec A G R js g₀ N)
      (fun X : ℝ => auxProb (w X) X) μ := by
  have h := hnode m A hA C₀ T w hT hw Ω μ Wn hWn (n * (N + 1))
    (fun l : Fin (n * (N + 1)) => js (finProdFinEquiv.symm l).1)
    (fun l : Fin (n * (N + 1)) => node R N (finProdFinEquiv.symm l).2)
  have h2 := h.continuous_comp (continuous_rsMap A js g₀ R N)
  refine h2.congr (fun _X : ℝ => Eventually.of_forall fun D : ℤ => ?_) ?_
  · funext k
    simp only [Function.comp_apply, rsMap, Vvec, riemannSum_succ, Equiv.symm_apply_apply]
  · have hae : ∀ᵐ x ∂μ, ∀ (k : Fin n) (i : Fin (N + 1)),
        G (js k) (1 + ((node R N i : ℝ) : ℂ) * I) x =
          noiseG A.isReal Wn (js k) (1 + ((node R N i : ℝ) : ℂ) * I) x := by
      refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ?_
      exact hGv (js k) (1 + ((node R N i : ℝ) : ℂ) * I) (by simp)
    filter_upwards [hae] with x hx
    funext k
    simp only [Function.comp_apply, rsMap, VLvec, riemannSum_succ, Equiv.symm_apply_apply, hx]

/-! ## The limit side -/

lemma measurable_G_at {Ω : Type} [MeasurableSpace Ω] {m : ℕ} (G : Fin m → ℂ → Ω → ℂ)
    (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1)) (j : Fin m) (z : ℂ) :
    Measurable (G j z) :=
  (hGm j).comp (measurable_id.prodMk measurable_const)

lemma measurable_VLvec {m n : ℕ} (A : ArithData m) {Ω : Type} [MeasurableSpace Ω]
    (G : Fin m → ℂ → Ω → ℂ) (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (R : ℝ) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ) (N : ℕ) :
    Measurable (VLvec A G R js g₀ N) := by
  refine Measurable.of_eval fun k => ?_
  unfold VLvec riemannSum cl
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  exact ((Complex.measurable_exp.comp (measurable_G_at G hGm _ _)).const_mul _).const_mul _

/-- The limit vector is almost everywhere measurable (the weights are
only continuous on `[-R, R]`, so this goes through the measure restricted to the interval). -/
lemma aemeasurable_Zvec {m n : ℕ} (A : ArithData m) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Fin m → ℂ → Ω → ℂ) (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (R : ℝ) (hR : 0 < R) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ)
    (hg₀ : ∀ k : Fin n, ContinuousOn (g₀ k) (Icc (-R) R)) :
    AEMeasurable (Zvec A G R js g₀) μ := by
  refine AEMeasurable.of_eval fun k => ?_
  unfold Zvec cl
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  refine AEStronglyMeasurable.aemeasurable ?_
  refine AEStronglyMeasurable.integral_prod_right'
    (f := fun p : Ω × ℝ => g₀ k p.2 * ((1 + (p.2 : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ) *
      Complex.exp (G (js k) (1 + (p.2 : ℂ) * I) p.1))) ?_
  have h1 : AEStronglyMeasurable (g₀ k) (volume.restrict (Ioc (-R) R)) :=
    ((hg₀ k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h2 : Measurable (fun p : Ω × ℝ => G (js k) (1 + (p.2 : ℂ) * I) p.1) :=
    (hGm (js k)).comp (measurable_fst.prodMk
      (measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul_const I)))
  have h3 : Measurable (fun p : Ω × ℝ => (1 + (p.2 : ℂ) * I) ^ ((-(A.κ (js k) / 2) : ℝ) : ℂ)) :=
    (measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul_const I)).pow_const _
  exact h1.comp_snd.mul (h3.mul (Complex.measurable_exp.comp h2)).aestronglyMeasurable

/-- `VL_N → Z` in distribution as `N → ∞`: almost surely `t ↦ G_j(1+it)` is continuous (`G` is
almost surely holomorphic on `Re z > 0`), so the Riemann sums converge (`RiemannSumConv`,
part 1). -/
theorem limit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (A : ArithData m) (G : Fin m → ℂ → Ω → ℂ)
    (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (hGh : ∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re})
    (R : ℝ) (hR : 0 < R) (n : ℕ) (js : Fin n → Fin m) (g₀ : Fin n → ℝ → ℂ)
    (hg₀ : ∀ k : Fin n, ContinuousOn (g₀ k) (Icc (-R) R)) :
    TendstoInDistribution (VLvec A G R js g₀) atTop (Zvec A G R js g₀) (fun _ : ℕ => μ) μ := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun N : ℕ => (measurable_VLvec A G hGm R js g₀ N).aemeasurable)
    (aemeasurable_Zvec A μ G hGm R hR js g₀ hg₀) ?_
  filter_upwards [ae_all_iff.mpr hGh] with x hx
  refine tendsto_pi_nhds.mpr fun k => ?_
  have hG : Continuous (fun t : ℝ => G (js k) (1 + (t : ℂ) * I) x) :=
    (hx (js k)).continuousOn.comp_continuous (by fun_prop)
      (fun t : ℝ => by simp : ∀ t : ℝ, (1 + (t : ℂ) * I) ∈ {z : ℂ | 0 < z.re})
  have hcont : ContinuousOn (fun t : ℝ => cl A js g₀ k t (G (js k) (1 + (t : ℂ) * I) x))
      (Icc (-R) R) := by
    unfold cl
    exact (hg₀ k).mul ((continuous_linePow _).mul (Complex.continuous_exp.comp hG)).continuousOn
  exact (riemannSumConv.1 R _ hR hcont).comp (tendsto_add_atTop_nat 1)

/-! ## Assembly -/

/-- The second conjunct of `Proposition_5_1`, assuming `NodeCLT`: `ApproxDist` with the
Riemann sums `V_{N,X}`. -/
theorem second (hnode : NodeCLT) (m : ℕ) (A : ArithData m) (hA : A.Hyp) (ρ : Fin m → ℕ → ℂ)
    (hρ : ∀ j : Fin m, IsDirichletInverse (A.lam j) (ρ j)) (C₀ : ℝ) (T : ℝ → ℝ)
    (w : ℝ → ℤ → ℝ) (hT : Admissible T) (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X))
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Wn : Fin (2 * m) → (ℝ → ℝ) → Ω → ℝ) (hWn : IsWhiteNoise μ (2 * m) Wn)
    (G : Fin m → ℂ → Ω → ℂ) (hGm : ∀ j : Fin m, Measurable (fun p : Ω × ℂ => G j p.2 p.1))
    (hGh : ∀ j : Fin m, ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z : ℂ => G j z x) {z : ℂ | 0 < z.re})
    (hGv : ∀ (j : Fin m) (z : ℂ), 0 < z.re → G j z =ᵐ[μ] noiseG A.isReal Wn j z)
    (R : ℝ) (hR : 0 < R) (n : ℕ) (js : Fin n → Fin m) (g : ℝ → Fin n → ℝ → ℂ)
    (g₀ : Fin n → ℝ → ℂ) (hg₀ : ∀ k : Fin n, ContinuousOn (g₀ k) (Icc (-R) R))
    (hg : ∀ᶠ X in atTop, ∀ k : Fin n, ContinuousOn (g X k) (Icc (-R) R))
    (hgu : ∀ k : Fin n, TendstoUniformlyOn (fun X : ℝ => g X k) (g₀ k) atTop (Icc (-R) R)) :
    TendstoInDistribution (Uvec A ρ T R js g) atTop (Zvec A G R js g₀)
      (fun X : ℝ => auxProb (w X) X) μ :=
  approxDist (Fin n → ℂ) (fun _ : ℝ => ℤ) (fun X : ℝ => auxProb (w X) X) Ω μ
    (Uvec A ρ T R js g) (fun N : ℕ => Vvec A T R js g₀ N) (fun N : ℕ => VLvec A G R js g₀ N)
    (Zvec A G R js g₀) (fun _X : ℝ => (measurable_of_countable _).aemeasurable)
    (nodes hnode m A hA C₀ T w hT hw Ω μ Wn hWn G hGv R n js g₀)
    (limit μ m A G hGm hGh R hR n js g₀ hg₀)
    (estimate m A hA ρ hρ C₀ T w hT hw R hR n js g g₀ hg₀ hg hgu)

end Prop51

/-- **Round 3c, `Prop51.lean`.** **Proposition 5.1** (functional form), assuming `NodeCLT`. -/
theorem proposition_5_1 (hnode : NodeCLT) : Proposition_5_1 := by
  intro m A hA ρ hρ C₀ T w hT hw
  refine ⟨Prop51.first m A hA ρ hρ C₀ T w hT hw, ?_⟩
  intro Ω _ μ _ Wn hWn G hGm hGh hGv R hR n js g g₀ hg₀ hg hgu
  exact Prop51.second hnode m A hA ρ hρ C₀ T w hT hw Ω μ Wn hWn G hGm hGh hGv R hR n js g g₀
    hg₀ hg hgu

end

end LocalSigns
