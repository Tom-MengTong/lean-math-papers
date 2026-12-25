import LocalSigns.Interfaces3b

/-!
# (5.3) at `z = 1`, (5.4) and the prime powers (round 3b, block F)

Proved here, assuming `PrimePowerTerms` (block H, `Transform.lean`) as a hypothesis:

* `logRatio : PrimePowerTerms → LogRatio`.

Route (the proof of Proposition 5.1, "The logarithmic derivative", with `a = 1/T`,
`Y = cutoffY X`, `L = log X`, on the segment `s = a(1+it)`, `|t| ≤ R`):

1. Algebra. `D_λ(s) B_λ(s) - 1` and `D'_λ(s) - D_λ(s) Q_λ(s)`, where
   `Q_λ(s) = -∑_{n ≤ Y} Λ_b(n) χ_D(n) n^{-1/2-s}` and `Λ_b(p^ℓ) = b(p,ℓ) log p` (`lamB`), are
   Dirichlet polynomials whose coefficients live on `Y < n ≤ Y²` (`dirPoly_mul_inv_sub_one`,
   `dDeriv_sub_mul_q`), by `λ * ρ = δ` and `λ log = Λ_b * λ`, the derivative of (2.1)
   (`sum_lamB_lam`). `G_{j,X} + ` the prime powers of (5.4) is the difference of the Dirichlet
   polynomials with coefficients `b(p,ℓ)/ℓ` at `az` and at `a` (`primeSumG_add_primePowerSum`),
   whose `t`-derivative is `ia Q_λ(a(1+it))`.
2. Coefficient bounds `‖e(n)‖ ≤ A d_J(n) n^a` with `A = Y^{-a}`, `H log Y · Y^{-a}`, `1`
   (`tailCoef_lam_rho_le`, `tailCoef_lam_lamB_le`, `rho_le_rpow`); a `t`-derivative costs a
   factor `a log Y²` (`deriv_coef_le`). Lemma 4.2 then holds along the segment (`ms_line`).
3. Only `D_λ B_λ - 1` needs a supremum in `t`, from the value at `0` and the derivative:
   `|F(t)| ≤ |F(0)| + Rc + (2c)⁻¹ ∫_{-R}^R |F'|²` (`norm_le_of_deriv`). The error of the
   logarithmic derivative is bounded by `∫_{-R}^R (c |D' - DQ|² + |B|²/c)` with `c = L^{|C|+1}`,
   since `1/|D| ≤ 2|B|` when `|DB - 1| ≤ 1/2`, so mean squares integrated in `t` suffice
   (`sum_integral_le`), with Markov's inequality (`markov`).
4. The deterministic step (`good_of`): if `|D_λ B_λ - 1| ≤ 1/2` on the segment, then
   `D_λ(a(1+it)) = D_λ(a) exp(G + P + ∫_0^t ia (D' - DQ)/D)`, since the derivative of
   `D_λ exp(-…)` vanishes (`ode_exp`).
5. The gap (4.5) (`gap_tendsto`, from `cutoff_asymp`) and `PrimePowerTerms` (with `ε/2`) make
   the probabilities of the bad events tend to zero (`bad_le`, `logRatio_of_pos`); a general `R`
   is replaced by `|R| + 1`.

Helper declarations are in the namespace `LocalSigns.LogRatio`.
-/

namespace LocalSigns

namespace LogRatio

open Complex Real MeasureTheory Set Filter Topology Classical

noncomputable section

/-! ## Dirichlet polynomials along the segment `s = a(1+it)` -/

lemma natCast_cpow_eq_exp {n : ℕ} (hn : n ≠ 0) (u : ℂ) :
    (n : ℂ) ^ u = Complex.exp ((Real.log n : ℂ) * u) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), Complex.natCast_log]

lemma dirPoly_const_mul (V : ℕ) (f : ℕ → ℂ) (D : ℤ) (s c : ℂ) :
    dirPoly V (fun n : ℕ => c * f n) D s = c * dirPoly V f D s := by
  rw [dirPoly, dirPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- The `t`-derivative of a Dirichlet polynomial along `s = a(1+it)`. -/
lemma hasDerivAt_dirPoly_line (V : ℕ) (e : ℕ → ℂ) (D : ℤ) (a t : ℝ) :
    HasDerivAt (fun τ : ℝ => dirPoly V e D ((a : ℂ) * (1 + (τ : ℂ) * I)))
      (dirPoly V (fun n : ℕ => -((a : ℂ) * I * (Real.log n : ℂ)) * e n) D
        ((a : ℂ) * (1 + (t : ℂ) * I))) t := by
  unfold dirPoly
  apply HasDerivAt.fun_sum
  intro n hn
  have hn0 : n ≠ 0 := by simp at hn; omega
  have hn0' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have h1 : HasDerivAt (fun u : ℂ => -((1 / 2 : ℂ) + (a : ℂ) * (1 + u * I)))
      (-((a : ℂ) * (1 * I))) (t : ℂ) :=
    (((((hasDerivAt_id' (t : ℂ)).mul_const I).const_add 1).const_mul (a : ℂ)).const_add
      (1 / 2 : ℂ)).neg
  have h2 := h1.const_cpow (c := (n : ℂ)) (Or.inl hn0')
  have h3 := (h2.const_mul (e n * (kronecker D n : ℂ))).comp_ofReal
  have heq : ∀ τ : ℝ,
      e n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ) * (1 + (τ : ℂ) * I)) =
        e n * (kronecker D n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (a : ℂ) * (1 + (τ : ℂ) * I))) := by
    intro τ
    rw [Complex.cpow_neg, div_eq_mul_inv]
  simp_rw [heq]
  convert h3 using 1
  rw [Complex.cpow_neg, ← Complex.natCast_log]
  field_simp

lemma continuous_dirPoly_line (V : ℕ) (e : ℕ → ℂ) (D : ℤ) (a : ℝ) :
    Continuous (fun τ : ℝ => dirPoly V e D ((a : ℂ) * (1 + (τ : ℂ) * I))) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_dirPoly_line V e D a t).continuousAt

/-- The coefficient of `χ_D(n) n^{-1/2-s}` in the product of two Dirichlet polynomials of
length `Y` at the same `s`: the convolution restricted to `u, v ≤ Y`. -/
def convY (f g : ℕ → ℂ) (Y n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal.filter (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y), f x.1 * g x.2

lemma dirPoly_mul_same (f g : ℕ → ℂ) (Y : ℕ) (D : ℤ) (s : ℂ) :
    dirPoly Y f D s * dirPoly Y g D s =
      ∑ n ∈ Finset.Icc 1 (Y * Y), convY f g Y n * (kronecker D n : ℂ) /
        (n : ℂ) ^ ((1 / 2 : ℂ) + s) := by
  rw [dirPoly, dirPoly, Finset.sum_mul_sum, ← Finset.sum_product', regroup]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [convY, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨⟨hxn, hn0⟩, -, -⟩ := hx
  have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hxn; exact hn0 hxn.symm
  have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hxn; exact hn0 hxn.symm
  rw [← hxn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, kronecker_mul, Int.cast_mul]
  have n1 := natCast_cpow_ne_zero h1 ((1 / 2 : ℂ) + s)
  have n2 := natCast_cpow_ne_zero h2 ((1 / 2 : ℂ) + s)
  field_simp

lemma convY_eq_full (f g : ℕ → ℂ) (Y n : ℕ) (hn : n ≤ Y) :
    convY f g Y n = ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 := by
  rw [convY, Finset.filter_true_of_mem]
  intro x hx
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ∣ n := ⟨x.2, hx'.1.symm⟩
  have h2 : x.2 ∣ n := ⟨x.1, by rw [mul_comm]; exact hx'.1.symm⟩
  exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hx'.2) h1).trans hn,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hx'.2) h2).trans hn⟩

/-! ## Mean squares, Markov's inequality, averages in `t` -/

/-- Lemma 4.2 along the segment, for coefficients normalized as `‖e n‖ ≤ A d_J(n) n^a`. -/
lemma ms_line (J : ℕ) (X B : ℝ) (w : ℤ → ℝ) (V : ℕ) (A : ℝ)
    (h42 : ∀ c : ℕ → ℂ, (∀ n : ℕ, ‖c n‖ ≤ A * (divisorFn J n : ℝ) / Real.sqrt (n : ℝ)) →
      (∑ D ∈ auxRange X, w D * ‖∑ n ∈ Finset.Icc 1 V, c n * (kronecker D n : ℂ)‖ ^ 2) ≤ B)
    (e : ℕ → ℂ) (a : ℝ) (he : ∀ n : ℕ, 1 ≤ n → ‖e n‖ ≤ A * (divisorFn J n : ℝ) * (n : ℝ) ^ a)
    (t : ℝ) :
    ∑ D ∈ auxRange X, w D * ‖dirPoly V e D ((a : ℂ) * (1 + (t : ℂ) * I))‖ ^ 2 ≤ B := by
  set s : ℂ := (a : ℂ) * (1 + (t : ℂ) * I) with hs
  set c : ℕ → ℂ := fun n : ℕ => if n = 0 then 0 else e n / (n : ℂ) ^ ((1 / 2 : ℂ) + s) with hc
  have hcb : ∀ n : ℕ, ‖c n‖ ≤ A * (divisorFn J n : ℝ) / Real.sqrt (n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    have hn0 : n ≠ 0 := hn.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [c, hn0, ite_false]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hn]
    have hre : ((1 / 2 : ℂ) + s).re = 1 / 2 + a := by simp [s]
    rw [hre, Real.rpow_add hn', ← Real.sqrt_eq_rpow]
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn' a
    rw [div_le_div_iff₀ (by positivity) hsq]
    calc ‖e n‖ * Real.sqrt n ≤ (A * (divisorFn J n : ℝ) * (n : ℝ) ^ a) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (he n hn) hsq.le
      _ = A * (divisorFn J n : ℝ) * (Real.sqrt n * (n : ℝ) ^ a) := by ring
  have hsum : ∀ D : ℤ, dirPoly V e D s = ∑ n ∈ Finset.Icc 1 V, c n * (kronecker D n : ℂ) := by
    intro D
    rw [dirPoly]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by simp at hn; omega
    simp only [c, hn0, ite_false]
    ring
  simp_rw [hsum]
  exact h42 c hcb

/-- Markov's inequality for finite weights. -/
lemma markov (S : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D) (Z : ℤ → ℝ)
    (hZ : ∀ D : ℤ, 0 ≤ Z D) (c : ℝ) (hc : 0 < c) :
    ∑ D ∈ S.filter (fun D : ℤ => c < Z D), w D ≤ (∑ D ∈ S, w D * Z D) / c := by
  rw [le_div_iff₀ hc, Finset.sum_mul]
  calc ∑ D ∈ S.filter (fun D : ℤ => c < Z D), w D * c
      ≤ ∑ D ∈ S.filter (fun D : ℤ => c < Z D), w D * Z D := by
        apply Finset.sum_le_sum; intro D hD
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hD).2.le (hw D)
    _ ≤ ∑ D ∈ S, w D * Z D :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun D _ _ => mul_nonneg (hw D) (hZ D))

/-- The finite average commutes with the integral over `[-R, R]`. -/
lemma sum_integral_le (S : Finset ℤ) (w : ℤ → ℝ) (g : ℤ → ℝ → ℝ)
    (hg : ∀ D : ℤ, Continuous (g D)) (R B : ℝ) (hR : 0 ≤ R)
    (hB : ∀ t : ℝ, ∑ D ∈ S, w D * g D t ≤ B) :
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
        · intro t _; exact hB t
    _ = 2 * R * B := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The supremum on `[-R, R]` from the value at `0` and the derivative. -/
lemma norm_le_of_deriv (F F' : ℝ → ℂ) (hF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hF' : Continuous F') (R c : ℝ) (hc : 0 < c) (t : ℝ) (ht : t ∈ Icc (-R) R) :
    ‖F t‖ ≤ ‖F 0‖ + R * c + (∫ τ in (-R)..R, ‖F' τ‖ ^ 2) / (2 * c) := by
  have hR : 0 ≤ R := by linarith [ht.1, ht.2]
  have hFTC : ∫ τ in (0 : ℝ)..t, F' τ = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hF'.intervalIntegrable _ _)
  have h1 : ‖F t - F 0‖ ≤ |∫ τ in (0 : ℝ)..t, ‖F' τ‖| := by
    rw [← hFTC]; exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hcont : Continuous (fun τ : ℝ => ‖F' τ‖) := hF'.norm
  have h2 : |∫ τ in (0 : ℝ)..t, ‖F' τ‖| ≤ ∫ τ in (-R)..R, ‖F' τ‖ := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h0 (fun _ _ => norm_nonneg _))]
      apply intervalIntegral.integral_mono_interval (by linarith) h0 ht.2
      · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
      · exact hcont.intervalIntegrable _ _
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg h0 (fun _ _ => norm_nonneg _))]
      apply intervalIntegral.integral_mono_interval ht.1 h0 hR
      · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
      · exact hcont.intervalIntegrable _ _
  have h3 : ∫ τ in (-R)..R, ‖F' τ‖ ≤ ∫ τ in (-R)..R, (c / 2 + ‖F' τ‖ ^ 2 / (2 * c)) := by
    apply intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
    · exact (continuous_const.add ((hcont.pow 2).div_const _)).intervalIntegrable _ _
    · intro τ _
      have := sq_nonneg (‖F' τ‖ - c)
      have e : c / 2 + ‖F' τ‖ ^ 2 / (2 * c) = (c ^ 2 + ‖F' τ‖ ^ 2) / (2 * c) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
  have h4 : ∫ τ in (-R)..R, (c / 2 + ‖F' τ‖ ^ 2 / (2 * c)) =
      R * c + (∫ τ in (-R)..R, ‖F' τ‖ ^ 2) / (2 * c) := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => c / 2) volume (-R) R := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun τ : ℝ => ‖F' τ‖ ^ 2 / (2 * c)) volume (-R) R :=
      ((hcont.pow 2).div_const _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_div, smul_eq_mul]
    ring
  calc ‖F t‖ ≤ ‖F 0‖ + ‖F t - F 0‖ := norm_le_insert' _ _
    _ ≤ _ := by linarith

/-! ## Integrating the logarithmic derivative -/

/-- If `d` has derivative `c d'` and `h` has derivative `c q`, with `h(0) = 0` and `d ≠ 0` on
`[-R, R]`, then `d(t) = d(0) exp(h(t) + ∫_0^t c (d' - d q)/d)` there: the derivative of
`d exp(-(h + ∫_0^t …))` vanishes. -/
lemma ode_exp (d d' q h : ℝ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ t : ℝ, HasDerivAt d (c * d' t) t) (hh : ∀ t : ℝ, HasDerivAt h (c * q t) t)
    (hd' : Continuous d') (hq : Continuous q)
    (hne : ∀ t ∈ Icc (-R) R, d t ≠ 0) (h0 : h 0 = 0) (t : ℝ) (ht : t ∈ Icc (-R) R) :
    d t = d 0 * Complex.exp (h t + ∫ τ in (0 : ℝ)..t, c * (d' τ - d τ * q τ) / d τ) := by
  have hdc : Continuous d := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  set g : ℝ → ℂ := fun τ : ℝ => c * (d' τ - d τ * q τ) / d τ with hg
  have hnum : Continuous (fun τ : ℝ => c * (d' τ - d τ * q τ)) :=
    continuous_const.mul (hd'.sub (hdc.mul hq))
  have hgm : Measurable g := hnum.measurable.div hdc.measurable
  have hgc : ∀ τ ∈ Icc (-R) R, ContinuousAt g τ := fun τ hτ =>
    hnum.continuousAt.div hdc.continuousAt (hne τ hτ)
  have hgi : ∀ τ ∈ Icc (-R) R, IntervalIntegrable g volume 0 τ := by
    intro τ hτ
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx' : x ∈ Icc (-R) R := by
      rcases le_total 0 τ with h | h
      · rw [uIcc_of_le h] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2, hτ.2]⟩
      · rw [uIcc_of_ge h] at hx; exact ⟨by linarith [hx.1, hτ.1], by linarith [hx.2]⟩
    exact (hgc x hx').continuousWithinAt
  set E : ℝ → ℂ := fun τ : ℝ => ∫ x in (0 : ℝ)..τ, g x with hE
  have hEd : ∀ τ ∈ Icc (-R) R, HasDerivAt E (g τ) τ := fun τ hτ =>
    intervalIntegral.integral_hasDerivAt_right (hgi τ hτ)
      hgm.stronglyMeasurable.stronglyMeasurableAtFilter (hgc τ hτ)
  set φ : ℝ → ℂ := fun τ : ℝ => d τ * Complex.exp (-(h τ + E τ)) with hφ
  have hφd : ∀ τ ∈ Icc (-R) R, HasDerivAt φ 0 τ := by
    intro τ hτ
    have h1 := ((hh τ).fun_add (hEd τ hτ)).fun_neg.cexp
    have h2 := (hd τ).fun_mul h1
    convert h2 using 1
    simp only [g]
    field_simp [hne τ hτ]
    ring
  have hconst : ‖φ t - φ 0‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ : ℝ => (0 : ℂ))
      (fun x hx => (hφd x hx).hasDerivWithinAt) (fun _ _ => by simp) (convex_Icc _ _)
      ⟨by linarith, hR⟩ ht
  have hφt : φ t = φ 0 := by
    rw [zero_mul] at hconst
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hconst)
  have hE0 : E 0 = 0 := intervalIntegral.integral_same
  simp only [φ, h0, hE0, add_zero, neg_zero, Complex.exp_zero, mul_one] at hφt
  calc d t = d t * Complex.exp (-(h t + E t)) * Complex.exp (h t + E t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = d 0 * Complex.exp (h t + E t) := by rw [hφt]

/-! ## The coefficients of `log` and of the logarithmic derivative -/

variable {m : ℕ}

/-- `b(p, ℓ)/ℓ` at `n = p^ℓ` (`ℓ ≥ 1`), and `0` off prime powers. -/
def lamTilde (A : ArithData m) (j : Fin m) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    A.b j n.minFac (n.factorization n.minFac) / (n.factorization n.minFac : ℂ)
  else 0

/-- `b(p, ℓ) log p` at `n = p^ℓ` (`ℓ ≥ 1`), and `0` off prime powers. -/
def lamB (A : ArithData m) (j : Fin m) (n : ℕ) : ℂ := (Real.log n : ℂ) * lamTilde A j n

lemma lamTilde_prime_pow (A : ArithData m) (j : Fin m) {p : ℕ} (hp : p.Prime) {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) : lamTilde A j (p ^ ℓ) = A.b j p ℓ / (ℓ : ℂ) := by
  have hpp : IsPrimePow (p ^ ℓ) := hp.isPrimePow.pow hℓ
  simp only [lamTilde, hpp, ↓reduceIte]
  rw [hp.pow_minFac hℓ, hp.factorization_pow, Finsupp.single_eq_same]

lemma lamB_prime_pow (A : ArithData m) (j : Fin m) {p : ℕ} (hp : p.Prime) {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) : lamB A j (p ^ ℓ) = A.b j p ℓ * (Real.log p : ℂ) := by
  rw [lamB, lamTilde_prime_pow A j hp hℓ, Nat.cast_pow, Real.log_pow]
  have : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  push_cast
  field_simp

lemma lamB_of_not (A : ArithData m) (j : Fin m) {n : ℕ} (hn : ¬ IsPrimePow n) :
    lamB A j n = 0 := by
  simp [lamB, lamTilde, hn]

lemma lamTilde_of_not (A : ArithData m) (j : Fin m) {n : ℕ} (hn : ¬ IsPrimePow n) :
    lamTilde A j n = 0 := by
  simp [lamTilde, hn]

lemma norm_lamB_le (A : ArithData m) (hA : A.Hyp) (j : Fin m) (n : ℕ) :
    ‖lamB A j n‖ ≤ A.H * Real.log n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    rw [lamB_prime_pow A j hp hk.ne', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlp, Nat.cast_pow, Real.log_pow]
    have hb := hA.bound j p k hp hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc ‖A.b j p k‖ * Real.log p ≤ A.H * Real.log p := mul_le_mul_of_nonneg_right hb hlp
      _ ≤ A.H * (k * Real.log p) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); nlinarith
  · rw [lamB_of_not A j h, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)

lemma sum_lamB_filter (A : ArithData m) (j : Fin m) (n : ℕ) (f : ℕ → ℂ) :
    ∑ d ∈ n.divisors, lamB A j d * f d =
      ∑ d ∈ n.divisors.filter IsPrimePow, lamB A j d * f d := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · rfl
  · rw [lamB_of_not A j h, zero_mul]

/-- `λ log = Λ_b * λ` (differentiate (2.1)). -/
lemma sum_lamB_lam (A : ArithData m) (hA : A.Hyp) (j : Fin m) (n : ℕ) :
    ∑ d ∈ n.divisors, lamB A j d * A.lam j (n / d) = A.lam j n * (Real.log n : ℂ) := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [Nat.sum_divisors_prime_pow hp]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [lamB]
    rw [Finset.sum_range_succ']
    have h0 : lamB A j (p ^ 0) = 0 := by simp [lamB]
    rw [h0, zero_mul, add_zero]
    have hterm : ∀ i ∈ Finset.range k, lamB A j (p ^ (i + 1)) * A.lam j (p ^ k / p ^ (i + 1)) =
        (Real.log p : ℂ) * (A.b j p (i + 1) * A.lam j (p ^ (k - (i + 1)))) := by
      intro i hi
      have hik : i + 1 ≤ k := by simp at hi; omega
      rw [lamB_prime_pow A j hp (Nat.succ_ne_zero i), Nat.pow_div hik hp.pos]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← sum_Icc_eq_sum_range (fun s : ℕ => A.b j p s * A.lam j (p ^ (k - s))) k,
      ← hA.log_factor j p k hp hk, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  · intro a b ha hb hab iha ihb
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [sum_lamB_filter, Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab)]
    have e1 : ∑ d ∈ a.divisors.filter IsPrimePow, lamB A j d * A.lam j (a * b / d) =
        A.lam j b * ∑ d ∈ a.divisors, lamB A j d * A.lam j (a / d) := by
      rw [sum_lamB_filter A j a (fun d : ℕ => A.lam j (a / d)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hda : d ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [← Nat.div_mul_right_comm hda, hA.mult j _ _ (Nat.Coprime.coprime_div_left hab hda)]
      ring
    have e2 : ∑ d ∈ b.divisors.filter IsPrimePow, lamB A j d * A.lam j (a * b / d) =
        A.lam j a * ∑ d ∈ b.divisors, lamB A j d * A.lam j (b / d) := by
      rw [sum_lamB_filter A j b (fun d : ℕ => A.lam j (b / d)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdb : d ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [Nat.mul_div_assoc a hdb, hA.mult j _ _ (Nat.Coprime.coprime_div_right hab hdb)]
      ring
    rw [e1, e2, iha, ihb, hA.mult j a b hab, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast ha0) (by exact_mod_cast hb0)]
    push_cast
    ring

/-- The same identity over divisor pairs. -/
lemma conv_lam_lamB (A : ArithData m) (hA : A.Hyp) (j : Fin m) (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, A.lam j x.1 * lamB A j x.2 = A.lam j n * (Real.log n : ℂ) := by
  rw [Nat.sum_divisorsAntidiagonal' (fun u v : ℕ => A.lam j u * lamB A j v),
    ← sum_lamB_lam A hA j n]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- `λ * ρ = δ` over divisor pairs. -/
lemma conv_lam_rho (lam ρ : ℕ → ℂ) (hρ : IsDirichletInverse lam ρ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, lam x.1 * ρ x.2 = if n = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun u v : ℕ => lam u * ρ v)]
  exact hρ n hn

/-! ## The prime sums as a difference of Dirichlet polynomials -/

lemma kronecker_one' (D : ℤ) : kronecker D 1 = 1 := by simp [kronecker]

lemma kronecker_pow (D : ℤ) (p ℓ : ℕ) : kronecker D (p ^ ℓ) = kronecker D p ^ ℓ := by
  induction ℓ with
  | zero => simp [kronecker_one']
  | succ ℓ ih => rw [pow_succ, kronecker_mul, ih, pow_succ]

lemma natPow_cpow (p ℓ : ℕ) (hp : p ≠ 0) (w : ℂ) :
    ((p ^ ℓ : ℕ) : ℂ) ^ ((1 / 2 : ℂ) + w) =
      (((Real.sqrt p : ℝ) : ℂ)) ^ ℓ * (p : ℂ) ^ ((ℓ : ℂ) * w) := by
  have hpℓ : p ^ ℓ ≠ 0 := pow_ne_zero _ hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [natCast_cpow_eq_exp hpℓ, natCast_cpow_eq_exp hp]
  have hsq : ((Real.sqrt p : ℝ) : ℂ) = Complex.exp (((Real.log p * (1 / 2) : ℝ) : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp', Complex.ofReal_exp]
  rw [hsq, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_pow, Real.log_pow]
  congr 1
  push_cast
  ring

/-- `G_{j,X} + ` the prime powers of (5.4), as a difference of Dirichlet polynomials with the
coefficients `b(p, ℓ)/ℓ`. -/
lemma primeSumG_add_primePowerSum (A : ArithData m) (j : Fin m) (Y : ℕ) (a : ℝ) (D : ℤ) (z : ℂ) :
    primeSumG A j Y a D z + primePowerSum A j Y a D z =
      dirPoly Y (lamTilde A j) D ((a : ℂ) * z) - dirPoly Y (lamTilde A j) D (a : ℂ) := by
  set P := (Finset.range (Y + 1)).filter Nat.Prime with hP
  set T : ℕ → Finset ℕ := fun p : ℕ => (Finset.Icc 1 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y) with hT
  set ψ : ℕ → ℕ → ℂ := fun p ℓ : ℕ =>
    A.b j p ℓ * (kronecker D p : ℂ) ^ ℓ / ((ℓ : ℂ) * ((Real.sqrt p : ℝ) : ℂ) ^ ℓ) *
      ((p : ℂ) ^ (-((ℓ : ℂ) * (a : ℂ) * z)) - (p : ℂ) ^ (-((ℓ : ℂ) * (a : ℂ)))) with hψ
  set φ : ℕ → ℂ := fun n : ℕ =>
    lamTilde A j n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ) * z) -
      lamTilde A j n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + (a : ℂ)) with hφ
  -- the left side as a double sum
  have hLHS : primeSumG A j Y a D z + primePowerSum A j Y a D z =
      ∑ p ∈ P, ∑ ℓ ∈ T p, ψ p ℓ := by
    rw [primeSumG, primePowerSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hpY : p ≤ Y := by have := Finset.mem_range.mp hp'.1; omega
    have hp2 := hp'.2.two_le
    have hsplit : T p = insert 1 ((Finset.Icc 2 Y).filter (fun ℓ : ℕ => p ^ ℓ ≤ Y)) := by
      ext ℓ
      simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · left; exact h.symm
        · right; exact ⟨⟨h, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨le_rfl, by omega⟩, by rw [pow_one]; exact hpY⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    simp only [ψ, hcoef, Nat.cast_one, one_mul, pow_one]
    have hs : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by exact_mod_cast hp'.2.pos)).ne'
    field_simp
  -- the right side as a sum over prime powers
  have hRHS : dirPoly Y (lamTilde A j) D ((a : ℂ) * z) - dirPoly Y (lamTilde A j) D (a : ℂ) =
      ∑ n ∈ (Finset.Icc 1 Y).filter IsPrimePow, φ n := by
    rw [dirPoly, dirPoly, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · simp [lamTilde_of_not A j h]
  rw [hLHS, hRHS, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (_ : ℕ) × ℕ => x.1 ^ x.2)
    (fun n : ℕ => (⟨n.minFac, n.factorization n.minFac⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, ℓ⟩ hx
    simp only [Finset.mem_sigma, P, T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx
    obtain ⟨⟨-, hp⟩, ⟨h1, -⟩, h3⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_pow _ _ hp.pos, h3⟩, hp.isPrimePow.pow (by omega)⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, hY⟩, hpp⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have hmp : n.minFac.Prime := Nat.minFac_prime (by
      rintro rfl; exact not_isPrimePow_one hpp)
    have heq := hpp.minFac_pow_factorization_eq
    have hk : 0 < n.factorization n.minFac :=
      hmp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
    have hkn : n.factorization n.minFac < n := Nat.factorization_lt _ hn0
    simp only [Finset.mem_sigma, P, T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    refine ⟨⟨?_, hmp⟩, ⟨hk, by omega⟩, by rw [heq]; exact hY⟩
    have := Nat.minFac_le (by omega : 0 < n)
    omega
  · rintro ⟨p, ℓ⟩ hx
    simp only [Finset.mem_sigma, P, T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx
    obtain ⟨⟨-, hp⟩, ⟨h1, -⟩, -⟩ := hx
    have hℓ : ℓ ≠ 0 := by omega
    simp only [hp.pow_minFac hℓ, hp.factorization_pow, Finsupp.single_eq_same]
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact hn.2.minFac_pow_factorization_eq
  · rintro ⟨p, ℓ⟩ hx
    simp only [Finset.mem_sigma, P, T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx
    obtain ⟨⟨-, hp⟩, ⟨h1, -⟩, -⟩ := hx
    have hℓ : ℓ ≠ 0 := by omega
    have hp0 : p ≠ 0 := hp.ne_zero
    simp only [φ, ψ]
    rw [lamTilde_prime_pow A j hp hℓ, kronecker_pow, natPow_cpow p ℓ hp0,
      natPow_cpow p ℓ hp0, Int.cast_pow, Complex.cpow_neg, Complex.cpow_neg]
    have hs : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
    have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
    have h1 := natCast_cpow_ne_zero hp0 ((ℓ : ℂ) * ((a : ℂ) * z))
    have h2 := natCast_cpow_ne_zero hp0 ((ℓ : ℂ) * (a : ℂ))
    rw [show (ℓ : ℂ) * (a : ℂ) * z = (ℓ : ℂ) * ((a : ℂ) * z) by ring]
    field_simp

/-! ## The remaining coefficients on `Y < n ≤ Y²` -/

/-- The coefficients `Y < n ≤ Y²` of the product of two Dirichlet polynomials of length `Y`. -/
def tailCoef (f g : ℕ → ℂ) (Y n : ℕ) : ℂ := if Y < n ∧ n ≤ Y * Y then convY f g Y n else 0

lemma sum_Icc_extend (Y : ℕ) (u : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 Y, u n = ∑ n ∈ Finset.Icc 1 (Y * Y), if n ≤ Y then u n else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans (Nat.le_mul_self Y)⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

lemma tailCoef_of_le {f g : ℕ → ℂ} {Y n : ℕ} (h : n ≤ Y) : tailCoef f g Y n = 0 := by
  unfold tailCoef
  split_ifs with hc
  · exact absurd hc.1 (by omega)
  · rfl

lemma tailCoef_of_lt {f g : ℕ → ℂ} {Y n : ℕ} (h : Y < n) (h' : n ≤ Y * Y) :
    tailCoef f g Y n = convY f g Y n := by
  unfold tailCoef
  split_ifs with hc
  · rfl
  · exact absurd ⟨h, h'⟩ hc

/-- (5.3), first line, exactly: `D_λ(s) B_λ(s) - 1` has only the coefficients `Y < n ≤ Y²`. -/
lemma dirPoly_mul_inv_sub_one (lam ρ : ℕ → ℂ) (hρ : IsDirichletInverse lam ρ) (Y : ℕ) (hY : 1 ≤ Y)
    (D : ℤ) (s : ℂ) :
    dirPoly Y lam D s * dirPoly Y ρ D s - 1 = dirPoly (Y * Y) (tailCoef lam ρ Y) D s := by
  rw [dirPoly_mul_same]
  have hsplit : ∀ n ∈ Finset.Icc 1 (Y * Y), convY lam ρ Y n * (kronecker D n : ℂ) /
      (n : ℂ) ^ ((1 / 2 : ℂ) + s) =
      (if n = 1 then (1 : ℂ) else 0) +
        tailCoef lam ρ Y n * (kronecker D n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + s) := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    rcases le_or_gt n Y with h | h
    · rw [convY_eq_full lam ρ Y n h, conv_lam_rho lam ρ hρ n hn'.1, tailCoef_of_le h]
      by_cases h1 : n = 1
      · subst h1; simp [kronecker_one']
      · simp [h1]
    · have h1 : n ≠ 1 := by omega
      rw [tailCoef_of_lt h hn'.2]
      simp [h1]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (Y * Y) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', dirPoly]
  simp only [h1, ↓reduceIte]
  ring

/-- The `s`-derivative of `D_λ`, and `Q_λ`. -/
def dDeriv (lam : ℕ → ℂ) (Y : ℕ) (D : ℤ) (s : ℂ) : ℂ :=
  dirPoly Y (fun n : ℕ => -(Real.log n : ℂ) * lam n) D s

def qPoly (A : ArithData m) (j : Fin m) (Y : ℕ) (D : ℤ) (s : ℂ) : ℂ := -dirPoly Y (lamB A j) D s

/-- (5.3), second line, exactly: `D'_λ - D_λ Q_λ` has only the coefficients `Y < n ≤ Y²`. -/
lemma dDeriv_sub_mul_q (A : ArithData m) (hA : A.Hyp) (j : Fin m) (Y : ℕ) (D : ℤ) (s : ℂ) :
    dDeriv (A.lam j) Y D s - dirPoly Y (A.lam j) D s * qPoly A j Y D s =
      dirPoly (Y * Y) (tailCoef (A.lam j) (lamB A j) Y) D s := by
  rw [qPoly, mul_neg, sub_neg_eq_add, dirPoly_mul_same, dDeriv, dirPoly, sum_Icc_extend,
    ← Finset.sum_add_distrib, dirPoly]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  rcases le_or_gt n Y with h | h
  · simp only [h, ↓reduceIte]
    rw [convY_eq_full _ _ Y n h, conv_lam_lamB A hA j n, tailCoef_of_le h]
    ring
  · simp only [show ¬ n ≤ Y by omega, ↓reduceIte]
    rw [tailCoef_of_lt h hn'.2, zero_add]

/-! ### Bounds for the coefficients -/

lemma norm_lam_le (A : ArithData m) (hA : A.Hyp) (j : Fin m) {k : ℕ} (hk : k ≠ 0) :
    ‖A.lam j k‖ ≤ (divisorFn (A.H + 1) k : ℝ) := by
  have := toAF_lam_le A hA j k
  rwa [toAF_apply _ hk] at this

lemma norm_rho_le (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) {k : ℕ} (hk : k ≠ 0) :
    ‖ρ k‖ ≤ (divisorFn (A.H + 1) k : ℝ) := by
  have := toAF_rho_le A hA j ρ hρ k
  rwa [toAF_apply _ hk] at this

lemma one_le_div_rpow (Y n : ℕ) (hY : 1 ≤ Y) (hn : Y < n) (a : ℝ) (ha : 0 ≤ a) :
    1 ≤ (Y : ℝ) ^ (-a) * (n : ℝ) ^ a := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [Real.rpow_neg hY'.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hY' a), one_mul]
  exact Real.rpow_le_rpow hY'.le (by exact_mod_cast hn.le) ha

lemma tailCoef_lam_rho_le (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (Y : ℕ) (hY : 1 ≤ Y) (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖tailCoef (A.lam j) ρ Y n‖ ≤
      (Y : ℝ) ^ (-a) * (divisorFn (2 * A.H + 2) n : ℝ) * (n : ℝ) ^ a := by
  rw [tailCoef]
  split_ifs with h
  · have hS : convY (A.lam j) ρ Y n = ∑ x ∈ n.divisorsAntidiagonal.filter
        (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y), toAF (A.lam j) x.1 * toAF ρ x.2 := by
      rw [convY]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hx).1
      have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hx'; exact hx'.2 hx'.1.symm
      have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hx'; exact hx'.2 hx'.1.symm
      rw [toAF_apply _ h1, toAF_apply _ h2]
    have hb : ‖convY (A.lam j) ρ Y n‖ ≤ (divisorFn (2 * A.H + 2) n : ℝ) := by
      rw [hS, show 2 * A.H + 2 = (A.H + 1) + (A.H + 1) by ring]
      exact norm_sum_conv_le _ _ _ _ (toAF_lam_le A hA j) (toAF_rho_le A hA j ρ hρ) n _
        (Finset.filter_subset _ _)
    have h1 := one_le_div_rpow Y n hY h.1 a ha
    calc ‖convY (A.lam j) ρ Y n‖ ≤ (divisorFn (2 * A.H + 2) n : ℝ) * 1 := by rw [mul_one]; exact hb
      _ ≤ (divisorFn (2 * A.H + 2) n : ℝ) * ((Y : ℝ) ^ (-a) * (n : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := by ring
  · rw [norm_zero]
    have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity

lemma tailCoef_lam_lamB_le (A : ArithData m) (hA : A.Hyp) (j : Fin m) (Y : ℕ) (hY : 1 ≤ Y)
    (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 1 ≤ n) :
    ‖tailCoef (A.lam j) (lamB A j) Y n‖ ≤
      (A.H * Real.log Y * (Y : ℝ) ^ (-a)) * (divisorFn (A.H + 2) n : ℝ) * (n : ℝ) ^ a := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlY : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  rw [tailCoef]
  split_ifs with h
  · have hb : ‖convY (A.lam j) (lamB A j) Y n‖ ≤
        A.H * Real.log Y * (divisorFn (A.H + 2) n : ℝ) := by
      rw [convY]
      calc ‖∑ x ∈ n.divisorsAntidiagonal.filter (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y),
            A.lam j x.1 * lamB A j x.2‖
          ≤ ∑ x ∈ n.divisorsAntidiagonal.filter (fun x : ℕ × ℕ => x.1 ≤ Y ∧ x.2 ≤ Y),
              (divisorFn (A.H + 1) x.1 : ℝ) * (A.H * Real.log Y) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
            have hx2 := Finset.mem_filter.mp hx
            have hx' := Nat.mem_divisorsAntidiagonal.mp hx2.1
            have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hx'; exact hx'.2 hx'.1.symm
            have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hx'; exact hx'.2 hx'.1.symm
            rw [norm_mul]
            apply mul_le_mul (norm_lam_le A hA j h1) _ (norm_nonneg _) (Nat.cast_nonneg _)
            refine (norm_lamB_le A hA j x.2).trans ?_
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h2)
              (by exact_mod_cast hx2.2.2)
        _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (divisorFn (A.H + 1) x.1 : ℝ) * (A.H * Real.log Y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = A.H * Real.log Y * (divisorFn (A.H + 2) n : ℝ) := by
            rw [Nat.sum_divisorsAntidiagonal
              (fun u _ : ℕ => (divisorFn (A.H + 1) u : ℝ) * (A.H * Real.log Y)),
              ← Finset.sum_mul, show A.H + 2 = (A.H + 1) + 1 by ring, divisorFn_succ]
            push_cast
            ring
    have h1 := one_le_div_rpow Y n hY h.1 a ha
    calc ‖convY (A.lam j) (lamB A j) Y n‖ ≤ A.H * Real.log Y * (divisorFn (A.H + 2) n : ℝ) * 1 := by
          rw [mul_one]; exact hb
      _ ≤ A.H * Real.log Y * (divisorFn (A.H + 2) n : ℝ) * ((Y : ℝ) ^ (-a) * (n : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · rw [norm_zero]
    positivity

lemma rho_le_rpow (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 1 ≤ n) :
    ‖ρ n‖ ≤ 1 * (divisorFn (A.H + 1) n : ℝ) * (n : ℝ) ^ a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow hn' ha
  calc ‖ρ n‖ ≤ (divisorFn (A.H + 1) n : ℝ) * 1 := by
        rw [mul_one]; exact norm_rho_le A hA j ρ hρ (by omega)
    _ ≤ (divisorFn (A.H + 1) n : ℝ) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The `t`-derivative costs at most `a log V` when the coefficients live on `n ≤ V`. -/
lemma deriv_coef_le (e : ℕ → ℂ) (V J : ℕ) (A a : ℝ) (ha : 0 ≤ a)
    (hsupp : ∀ n : ℕ, V < n → e n = 0)
    (he : ∀ n : ℕ, 1 ≤ n → ‖e n‖ ≤ A * (divisorFn J n : ℝ) * (n : ℝ) ^ a) (n : ℕ) (hn : 1 ≤ n) :
    ‖-((a : ℂ) * I * (Real.log n : ℂ)) * e n‖ ≤
      (a * Real.log V * A) * (divisorFn J n : ℝ) * (n : ℝ) ^ a := by
  rcases le_or_gt n V with h | h
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hlV : Real.log n ≤ Real.log V := Real.log_le_log hn' (by exact_mod_cast h)
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hl,
      mul_one]
    have hA : 0 ≤ A * (divisorFn J n : ℝ) * (n : ℝ) ^ a := (norm_nonneg _).trans (he n hn)
    calc a * Real.log n * ‖e n‖ ≤ a * Real.log V * (A * (divisorFn J n : ℝ) * (n : ℝ) ^ a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlV ha) (he n hn) (norm_nonneg _)
            (mul_nonneg ha (hl.trans hlV))
      _ = _ := by ring
  · rw [hsupp n h, mul_zero, norm_zero]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hA : 0 ≤ A * (divisorFn J n : ℝ) * (n : ℝ) ^ a := (norm_nonneg _).trans (he n hn)
    have hlV : 0 ≤ Real.log V := Real.log_natCast_nonneg V
    have : 0 ≤ (a * Real.log V) * (A * (divisorFn J n : ℝ) * (n : ℝ) ^ a) :=
      mul_nonneg (mul_nonneg ha hlV) hA
    linarith [show (a * Real.log V * A) * (divisorFn J n : ℝ) * (n : ℝ) ^ a =
      (a * Real.log V) * (A * (divisorFn J n : ℝ) * (n : ℝ) ^ a) by ring]

lemma tailCoef_supp (f g : ℕ → ℂ) (Y n : ℕ) (hn : Y * Y < n) : tailCoef f g Y n = 0 := by
  unfold tailCoef
  split_ifs with hc
  · exact absurd hc.2 (by omega)
  · rfl

/-! ## The deterministic step -/

lemma norm_integral_le_of_mem (g : ℝ → ℂ) (R t : ℝ) (ht : t ∈ Icc (-R) R)
    (hg : IntervalIntegrable (fun τ : ℝ => ‖g τ‖) volume (-R) R) :
    ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ ∫ τ in (-R)..R, ‖g τ‖ := by
  have hR : 0 ≤ R := by linarith [ht.1, ht.2]
  refine intervalIntegral.norm_integral_le_abs_integral_norm.trans ?_
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h0 (fun _ _ => norm_nonneg _))]
    exact intervalIntegral.integral_mono_interval (by linarith) h0 ht.2
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hg
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg h0 (fun _ _ => norm_nonneg _))]
    exact intervalIntegral.integral_mono_interval ht.1 h0 hR
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hg

lemma two_mul_le_add (x y c : ℝ) (hc : 0 < c) : 2 * x * y ≤ c * x ^ 2 + y ^ 2 / c := by
  have h := sq_nonneg (c * x - y)
  have e : c * x ^ 2 + y ^ 2 / c = (c ^ 2 * x ^ 2 + y ^ 2) / c := by field_simp
  rw [e, le_div_iff₀ hc]
  nlinarith

/-- The deterministic step: on the good event, the conclusion of `LogRatio` holds for `D`. -/
lemma good_of (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (Y : ℕ) (hY : 1 ≤ Y) (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (D : ℤ) (R ε c : ℝ) (hR : 0 ≤ R) (hc : 0 < c)
    (h1 : ∀ τ ∈ Icc (-R) R,
      ‖dirPoly (Y * Y) (tailCoef (A.lam j) ρ Y) D ((a : ℂ) * (1 + (τ : ℂ) * I))‖ ≤ min ε (1 / 2))
    (h2 : ∫ τ in (-R)..R,
      (c * ‖dirPoly (Y * Y) (tailCoef (A.lam j) (lamB A j) Y) D ((a : ℂ) * (1 + (τ : ℂ) * I))‖ ^ 2
        + ‖dirPoly Y ρ D ((a : ℂ) * (1 + (τ : ℂ) * I))‖ ^ 2 / c) ≤ ε / 2)
    (h3 : ∀ t ∈ Icc (-R) R, ‖primePowerSum A j Y a D (1 + (t : ℂ) * I) +
      ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε / 2) :
    ‖dirPoly Y (A.lam j) D (a : ℂ) * dirPoly Y ρ D (a : ℂ) - 1‖ ≤ ε ∧
    ∀ t ∈ Icc (-R) R, ∃ e : ℂ, ‖e‖ ≤ ε ∧
      dirPoly Y (A.lam j) D ((a : ℂ) * (1 + (t : ℂ) * I)) * dirPoly Y ρ D (a : ℂ) =
        dirPoly Y (A.lam j) D (a : ℂ) * dirPoly Y ρ D (a : ℂ) *
          Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I) -
            ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) + e) := by
  set s : ℝ → ℂ := fun τ : ℝ => (a : ℂ) * (1 + (τ : ℂ) * I) with hs
  have hs0 : s 0 = (a : ℂ) := by simp [s]
  have hR0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  set dd : ℝ → ℂ := fun τ : ℝ => dirPoly Y (A.lam j) D (s τ) with hdd
  set bb : ℝ → ℂ := fun τ : ℝ => dirPoly Y ρ D (s τ) with hbb
  set F₃ : ℝ → ℂ := fun τ : ℝ => dirPoly (Y * Y) (tailCoef (A.lam j) (lamB A j) Y) D (s τ)
    with hF₃
  have hF1 : ∀ τ : ℝ, dd τ * bb τ - 1 = dirPoly (Y * Y) (tailCoef (A.lam j) ρ Y) D (s τ) :=
    fun τ => dirPoly_mul_inv_sub_one _ ρ hρ Y hY D (s τ)
  have hDB : ∀ τ ∈ Icc (-R) R, 1 / 2 ≤ ‖dd τ‖ * ‖bb τ‖ := by
    intro τ hτ
    have h' : ‖dd τ * bb τ - 1‖ ≤ 1 / 2 := by
      rw [hF1]; exact (h1 τ hτ).trans (min_le_right _ _)
    rw [← norm_mul]
    have := norm_sub_norm_le (1 : ℂ) (dd τ * bb τ)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hne : ∀ τ ∈ Icc (-R) R, dd τ ≠ 0 := by
    intro τ hτ h0
    have := hDB τ hτ
    rw [h0, norm_zero, zero_mul] at this
    norm_num at this
  refine ⟨?_, ?_⟩
  · have := h1 0 hR0
    rw [← hF1] at this
    simp only [dd, bb, hs0] at this
    exact this.trans (min_le_left _ _)
  intro t ht
  have hd : ∀ τ : ℝ, HasDerivAt dd ((a : ℂ) * I * dDeriv (A.lam j) Y D (s τ)) τ := by
    intro τ
    have := hasDerivAt_dirPoly_line Y (A.lam j) D a τ
    convert this using 1
    rw [dDeriv, ← dirPoly_const_mul]
    congr 1
    funext n
    ring
  have hh : ∀ τ : ℝ, HasDerivAt
      (fun τ : ℝ => dirPoly Y (lamTilde A j) D (s τ) - dirPoly Y (lamTilde A j) D (a : ℂ))
      ((a : ℂ) * I * qPoly A j Y D (s τ)) τ := by
    intro τ
    have := (hasDerivAt_dirPoly_line Y (lamTilde A j) D a τ).sub_const
      (dirPoly Y (lamTilde A j) D (a : ℂ))
    convert this using 1
    rw [qPoly, show (a : ℂ) * I * -dirPoly Y (lamB A j) D (s τ) =
      (-((a : ℂ) * I)) * dirPoly Y (lamB A j) D (s τ) by ring, ← dirPoly_const_mul]
    congr 1
    funext n
    simp only [lamB]
    ring
  have hd'c : Continuous (fun τ : ℝ => dDeriv (A.lam j) Y D (s τ)) :=
    continuous_dirPoly_line Y _ D a
  have hqc : Continuous (fun τ : ℝ => qPoly A j Y D (s τ)) :=
    (continuous_dirPoly_line Y (lamB A j) D a).neg
  have h0 : dirPoly Y (lamTilde A j) D (s 0) - dirPoly Y (lamTilde A j) D (a : ℂ) = 0 := by
    rw [hs0, sub_self]
  have hode := ode_exp dd (fun τ : ℝ => dDeriv (A.lam j) Y D (s τ))
    (fun τ : ℝ => qPoly A j Y D (s τ))
    (fun τ : ℝ => dirPoly Y (lamTilde A j) D (s τ) - dirPoly Y (lamTilde A j) D (a : ℂ))
    ((a : ℂ) * I) R hR hd hh hd'c hqc hne h0 t ht
  set g : ℝ → ℂ := fun τ : ℝ => (a : ℂ) * I * (dDeriv (A.lam j) Y D (s τ) - dd τ *
    qPoly A j Y D (s τ)) / dd τ with hg
  set E : ℂ := ∫ τ in (0 : ℝ)..t, g τ with hE
  have hgF : ∀ τ : ℝ, g τ = (a : ℂ) * I * F₃ τ / dd τ := by
    intro τ
    simp only [g, F₃, dd]
    rw [dDeriv_sub_mul_q A hA j Y D (s τ)]
  -- the error of the logarithmic derivative
  have hEb : ‖E‖ ≤ ε / 2 := by
    have hddc : Continuous dd := continuous_dirPoly_line Y _ D a
    have hgc : ContinuousOn g (Icc (-R) R) := by
      have hnum : Continuous (fun τ : ℝ => (a : ℂ) * I * (dDeriv (A.lam j) Y D (s τ) - dd τ *
          qPoly A j Y D (s τ))) := continuous_const.mul (hd'c.sub (hddc.mul hqc))
      exact hnum.continuousOn.div hddc.continuousOn hne
    have hgi : IntervalIntegrable (fun τ : ℝ => ‖g τ‖) volume (-R) R := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      exact hgc.norm
    have hF₃c : Continuous F₃ := continuous_dirPoly_line _ _ D a
    have hbbc : Continuous bb := continuous_dirPoly_line Y ρ D a
    have hki : IntervalIntegrable (fun τ : ℝ => c * ‖F₃ τ‖ ^ 2 + ‖bb τ‖ ^ 2 / c) volume (-R) R :=
      ((continuous_const.mul (hF₃c.norm.pow 2)).add
        ((hbbc.norm.pow 2).div_const _)).intervalIntegrable _ _
    calc ‖E‖ ≤ ∫ τ in (-R)..R, ‖g τ‖ := norm_integral_le_of_mem g R t ht hgi
      _ ≤ ∫ τ in (-R)..R, (c * ‖F₃ τ‖ ^ 2 + ‖bb τ‖ ^ 2 / c) := by
          apply intervalIntegral.integral_mono_on (by linarith) hgi hki
          intro τ hτ
          have hdτ := hDB τ hτ
          have hdpos : 0 < ‖dd τ‖ := norm_pos_iff.mpr (hne τ hτ)
          rw [hgF τ, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ha0, mul_one]
          have hk : a * ‖F₃ τ‖ / ‖dd τ‖ ≤ 2 * ‖F₃ τ‖ * ‖bb τ‖ := by
            rw [div_le_iff₀ hdpos]
            have hF0 := norm_nonneg (F₃ τ)
            nlinarith [mul_le_mul_of_nonneg_left hdτ hF0]
          exact hk.trans (two_mul_le_add _ _ c hc)
      _ ≤ ε / 2 := h2
  refine ⟨E + (primePowerSum A j Y a D (1 + (t : ℂ) * I) +
    ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)), ?_, ?_⟩
  · calc _ ≤ ‖E‖ + ‖primePowerSum A j Y a D (1 + (t : ℂ) * I) +
          ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hEb (h3 t ht)
      _ = ε := by ring
  · have hode' : dd t = dd 0 * Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I) +
        primePowerSum A j Y a D (1 + (t : ℂ) * I) + E) := by
      rw [hode, primeSumG_add_primePowerSum]
    simp only [dd, s, hs0] at hode'
    rw [hode']
    have e1 : primeSumG A j Y a D (1 + (t : ℂ) * I) + primePowerSum A j Y a D (1 + (t : ℂ) * I) + E
        = primeSumG A j Y a D (1 + (t : ℂ) * I) - ((A.κ j / 2 : ℝ) : ℂ) *
          Complex.log (1 + (t : ℂ) * I) + (E + (primePowerSum A j Y a D (1 + (t : ℂ) * I) +
          ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I))) := by ring
    rw [e1]
    ring

/-! ## Probability bounds -/

lemma ite_w_nonneg (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D) (q : ℤ → Prop) [DecidablePred q] (D : ℤ) :
    0 ≤ (if q D then w D else 0) := by
  split_ifs
  · exact hw D
  · exact le_rfl

/-- A union bound for finite weights. -/
lemma sum_filter_le_four (S : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D)
    (p q₁ q₂ q₃ q₄ : ℤ → Prop) [DecidablePred p] [DecidablePred q₁] [DecidablePred q₂]
    [DecidablePred q₃] [DecidablePred q₄] (h : ∀ D ∈ S, p D → q₁ D ∨ q₂ D ∨ q₃ D ∨ q₄ D) :
    ∑ D ∈ S.filter p, w D ≤ ∑ D ∈ S.filter q₁, w D + ∑ D ∈ S.filter q₂, w D +
      ∑ D ∈ S.filter q₃, w D + ∑ D ∈ S.filter q₄, w D := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro D hD
  have n1 := ite_w_nonneg w hw q₁ D
  have n2 := ite_w_nonneg w hw q₂ D
  have n3 := ite_w_nonneg w hw q₃ D
  have n4 := ite_w_nonneg w hw q₄ D
  by_cases hp : p D
  · simp only [hp, ↓reduceIte]
    rcases h D hD hp with h1 | h2 | h3 | h4
    · simp only [h1, ↓reduceIte]; linarith
    · simp only [h2, ↓reduceIte]; linarith
    · simp only [h3, ↓reduceIte]; linarith
    · simp only [h4, ↓reduceIte]; linarith
  · simp only [hp, ↓reduceIte]
    linarith

/-- The bad event of `LogRatio`, for fixed `X`, bounded through Markov's inequality by the mean
squares of `D_λ B_λ - 1` and its `t`-derivative, `D'_λ - D_λ Q_λ`, `B_λ`, and the bad event of
the prime powers. -/
lemma bad_le (A : ArithData m) (hA : A.Hyp) (j : Fin m) (ρ : ℕ → ℂ)
    (hρ : IsDirichletInverse (A.lam j) ρ) (X : ℝ) (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D)
    (Y : ℕ) (hY : 1 ≤ Y) (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (R ε c : ℝ) (hR : 0 < R)
    (hε : 0 < ε) (hc : 0 < c) (M₁ M₁' M₂ M₃ : ℝ)
    (hM₁ : ∀ t : ℝ, ∑ D ∈ auxRange X, w D *
      ‖dirPoly (Y * Y) (tailCoef (A.lam j) ρ Y) D ((a : ℂ) * (1 + (t : ℂ) * I))‖ ^ 2 ≤ M₁)
    (hM₁' : ∀ t : ℝ, ∑ D ∈ auxRange X, w D *
      ‖dirPoly (Y * Y) (fun n : ℕ => -((a : ℂ) * I * (Real.log n : ℂ)) * tailCoef (A.lam j) ρ Y n)
        D ((a : ℂ) * (1 + (t : ℂ) * I))‖ ^ 2 ≤ M₁')
    (hM₂ : ∀ t : ℝ, ∑ D ∈ auxRange X, w D *
      ‖dirPoly Y ρ D ((a : ℂ) * (1 + (t : ℂ) * I))‖ ^ 2 ≤ M₂)
    (hM₃ : ∀ t : ℝ, ∑ D ∈ auxRange X, w D *
      ‖dirPoly (Y * Y) (tailCoef (A.lam j) (lamB A j) Y) D ((a : ℂ) * (1 + (t : ℂ) * I))‖ ^ 2
        ≤ M₃) :
    ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ (
        ‖dirPoly Y (A.lam j) D (a : ℂ) * dirPoly Y ρ D (a : ℂ) - 1‖ ≤ ε ∧
        ∀ t ∈ Icc (-R) R, ∃ e : ℂ, ‖e‖ ≤ ε ∧
          dirPoly Y (A.lam j) D ((a : ℂ) * (1 + (t : ℂ) * I)) * dirPoly Y ρ D (a : ℂ) =
            dirPoly Y (A.lam j) D (a : ℂ) * dirPoly Y ρ D (a : ℂ) *
              Complex.exp (primeSumG A j Y a D (1 + (t : ℂ) * I) -
                ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) + e))), w D ≤
      M₁ / (min ε (1 / 2) ^ 2 / 16) + 2 * R * M₁' / (min ε (1 / 2) ^ 2 / (8 * R)) +
        2 * R * (c * M₃ + M₂ / c) / (ε / 2) +
        ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ ∀ t ∈ Icc (-R) R,
          ‖primePowerSum A j Y a D (1 + (t : ℂ) * I) +
            ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε / 2), w D := by
  set η : ℝ := min ε (1 / 2) with hη
  have hη0 : 0 < η := lt_min hε (by norm_num)
  set s : ℝ → ℂ := fun τ : ℝ => (a : ℂ) * (1 + (τ : ℂ) * I) with hs
  set F₁ : ℤ → ℝ → ℂ := fun D τ => dirPoly (Y * Y) (tailCoef (A.lam j) ρ Y) D (s τ) with hF₁
  set F₁' : ℤ → ℝ → ℂ := fun D τ => dirPoly (Y * Y)
    (fun n : ℕ => -((a : ℂ) * I * (Real.log n : ℂ)) * tailCoef (A.lam j) ρ Y n) D (s τ) with hF₁'
  set F₃ : ℤ → ℝ → ℂ := fun D τ => dirPoly (Y * Y) (tailCoef (A.lam j) (lamB A j) Y) D (s τ)
    with hF₃
  set bb : ℤ → ℝ → ℂ := fun D τ => dirPoly Y ρ D (s τ) with hbb
  set Z₁ : ℤ → ℝ := fun D => ‖F₁ D 0‖ ^ 2 with hZ₁
  set Z₁' : ℤ → ℝ := fun D => ∫ τ in (-R)..R, ‖F₁' D τ‖ ^ 2 with hZ₁'
  set Z₂ : ℤ → ℝ := fun D => ∫ τ in (-R)..R, (c * ‖F₃ D τ‖ ^ 2 + ‖bb D τ‖ ^ 2 / c) with hZ₂
  have hZ₁0 : ∀ D : ℤ, 0 ≤ Z₁ D := fun D => by positivity
  have hZ₁'0 : ∀ D : ℤ, 0 ≤ Z₁' D := fun D =>
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  have hZ₂0 : ∀ D : ℤ, 0 ≤ Z₂ D := fun D =>
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  -- the union bound
  refine (sum_filter_le_four (auxRange X) w hw _ (fun D : ℤ => η ^ 2 / 16 < Z₁ D)
    (fun D : ℤ => η ^ 2 / (8 * R) < Z₁' D) (fun D : ℤ => ε / 2 < Z₂ D)
    (fun D : ℤ => ¬ ∀ t ∈ Icc (-R) R, ‖primePowerSum A j Y a D (1 + (t : ℂ) * I) +
      ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε / 2) ?_).trans ?_
  · intro D _ hbad
    by_contra hcon
    simp only [not_or, not_lt, not_not] at hcon
    obtain ⟨g1, g2, g3, g4⟩ := hcon
    apply hbad
    -- the supremum of `|D_λ B_λ - 1|`
    have hsup : ∀ τ ∈ Icc (-R) R, ‖F₁ D τ‖ ≤ η := by
      intro τ hτ
      have hc1 : 0 < η / (4 * R) := by positivity
      have hb := norm_le_of_deriv (F₁ D) (F₁' D)
        (fun t => hasDerivAt_dirPoly_line (Y * Y) _ D a t)
        (continuous_dirPoly_line (Y * Y) _ D a) R (η / (4 * R)) hc1 τ hτ
      have h0 : ‖F₁ D 0‖ ≤ η / 4 := by
        by_contra hlt
        push Not at hlt
        have : (η / 4) ^ 2 < ‖F₁ D 0‖ ^ 2 := by
          apply pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        have : η ^ 2 / 16 < Z₁ D := by simp only [Z₁]; nlinarith
        linarith
      have h1 : (∫ τ in (-R)..R, ‖F₁' D τ‖ ^ 2) / (2 * (η / (4 * R))) ≤ η / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : Z₁' D ≤ η ^ 2 / (8 * R) := g2
        simp only [Z₁'] at this
        calc (∫ τ in (-R)..R, ‖F₁' D τ‖ ^ 2) ≤ η ^ 2 / (8 * R) := this
          _ = η / 4 * (2 * (η / (4 * R))) := by field_simp; ring
      have h2 : R * (η / (4 * R)) = η / 4 := by field_simp
      linarith
    exact good_of A hA j ρ hρ Y hY a ha0 ha1 D R ε c hR.le hc hsup g3 g4
  -- Markov for each event
  have m1 := markov (auxRange X) w hw Z₁ hZ₁0 (η ^ 2 / 16) (by positivity)
  have m2 := markov (auxRange X) w hw Z₁' hZ₁'0 (η ^ 2 / (8 * R)) (by positivity)
  have m3 := markov (auxRange X) w hw Z₂ hZ₂0 (ε / 2) (by positivity)
  have e1 : ∑ D ∈ auxRange X, w D * Z₁ D ≤ M₁ := by
    have := hM₁ 0
    simpa [Z₁, F₁, s] using this
  have e2 : ∑ D ∈ auxRange X, w D * Z₁' D ≤ 2 * R * M₁' :=
    sum_integral_le (auxRange X) w (fun D τ => ‖F₁' D τ‖ ^ 2)
      (fun D => (continuous_dirPoly_line (Y * Y) _ D a).norm.pow 2) R M₁' hR.le hM₁'
  have e3 : ∑ D ∈ auxRange X, w D * Z₂ D ≤ 2 * R * (c * M₃ + M₂ / c) := by
    apply sum_integral_le (auxRange X) w (fun D τ => c * ‖F₃ D τ‖ ^ 2 + ‖bb D τ‖ ^ 2 / c)
      (fun D => (continuous_const.mul ((continuous_dirPoly_line (Y * Y) _ D a).norm.pow 2)).add
        (((continuous_dirPoly_line Y ρ D a).norm.pow 2).div_const _)) R _ hR.le
    intro t
    have h3 := hM₃ t
    have h2 := hM₂ t
    calc ∑ D ∈ auxRange X, w D * (c * ‖F₃ D t‖ ^ 2 + ‖bb D t‖ ^ 2 / c)
        = c * ∑ D ∈ auxRange X, w D * ‖F₃ D t‖ ^ 2 +
            (∑ D ∈ auxRange X, w D * ‖bb D t‖ ^ 2) / c := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun D _ => ?_
          ring
      _ ≤ c * M₃ + M₂ / c := by
          apply add_le_add (mul_le_mul_of_nonneg_left h3 hc.le)
          exact div_le_div_of_nonneg_right h2 hc.le
  have k1 : ∑ D ∈ (auxRange X).filter (fun D : ℤ => η ^ 2 / 16 < Z₁ D), w D ≤
      M₁ / (η ^ 2 / 16) := m1.trans (div_le_div_of_nonneg_right e1 (by positivity))
  have k2 : ∑ D ∈ (auxRange X).filter (fun D : ℤ => η ^ 2 / (8 * R) < Z₁' D), w D ≤
      2 * R * M₁' / (η ^ 2 / (8 * R)) := m2.trans (div_le_div_of_nonneg_right e2 (by positivity))
  have k3 : ∑ D ∈ (auxRange X).filter (fun D : ℤ => ε / 2 < Z₂ D), w D ≤
      2 * R * (c * M₃ + M₂ / c) / (ε / 2) :=
    m3.trans (div_le_div_of_nonneg_right e3 (by positivity))
  linarith

/-! ## The gap (4.5) -/

/-- (4.5): `Y^{-2a} L^C → 0` for every fixed `C`. -/
lemma gap_tendsto (T : ℝ → ℝ) (hT : Admissible T) (C : ℝ) :
    Tendsto (fun X : ℝ => ((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ C) atTop (𝓝 0) := by
  obtain ⟨X₁, hX₁⟩ := cutoff_asymp 1 (C + 1) 0 0
  have hupper : ∀ᶠ X in atTop,
      ((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ C ≤ (Real.log X)⁻¹ := by
    filter_upwards [hT.1.eventually_ge_atTop 1, hT.2, eventually_ge_atTop (Real.exp 1),
      eventually_ge_atTop X₁] with X h1 h2 h3 h4
    obtain ⟨-, -, -, -, hg⟩ := hX₁ X h4
    have hg' := hg (T X) h1 h2
    have hL1 : 1 ≤ Real.log X := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
    have hL0 : 0 < Real.log X := by linarith
    rw [Real.rpow_add hL0, Real.rpow_one] at hg'
    have : ((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ C * Real.log X ≤ 1 := by
      calc _ = 1 * ((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * (Real.log X ^ C * Real.log X) := by ring
        _ ≤ 1 := hg'
    rw [← one_div, le_div_iff₀ hL0]
    exact this
  have hlower : ∀ᶠ X in atTop, 0 ≤ ((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ C := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X h
    have : 0 ≤ Real.log X := Real.log_nonneg h
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    Real.tendsto_log_atTop.inv_tendsto_atTop hlower hupper

/-! ## Assembly -/

lemma le_abs_mul_of_nonneg (K x : ℝ) (hx : 0 ≤ x) : K * x ≤ |K| * x :=
  mul_le_mul_of_nonneg_right (le_abs_self K) hx

/-- `LogRatio` for `R > 0`. -/
theorem logRatio_of_pos (hpp : PrimePowerTerms) (m : ℕ) (A : ArithData m) (hA : A.Hyp)
    (j : Fin m) (ρ : ℕ → ℂ) (hρ : IsDirichletInverse (A.lam j) ρ) (C₀ R : ℝ) (hR : 0 < R)
    (T : ℝ → ℝ) (w : ℝ → ℤ → ℝ) (hT : Admissible T)
    (hw : ∀ᶠ X in atTop, IsAuxMeasure X C₀ (w X)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X : ℝ => ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ (
        ‖dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
            dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) - 1‖ ≤ ε ∧
        ∀ t ∈ Icc (-R) R, ∃ e : ℂ, ‖e‖ ≤ ε ∧
          dirPoly (cutoffY X) (A.lam j) D (((1 / T X : ℝ) : ℂ) * (1 + (t : ℂ) * I)) *
              dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) =
            dirPoly (cutoffY X) (A.lam j) D ((1 / T X : ℝ) : ℂ) *
              dirPoly (cutoffY X) ρ D ((1 / T X : ℝ) : ℂ) *
              Complex.exp (primeSumG A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) -
                ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I) + e))), w X D)
      atTop (𝓝 0) := by
  obtain ⟨C₁, K₁, X₁, h₁⟩ := lemma_4_2 (2 * A.H + 2) (by omega) C₀
  obtain ⟨C₂, K₂, X₂, h₂⟩ := lemma_4_2 (A.H + 1) (by omega) C₀
  obtain ⟨C₃, K₃, X₃, h₃⟩ := lemma_4_2 (A.H + 2) (by omega) C₀
  obtain ⟨X₄, h₄⟩ := cutoff_asymp 0 0 (max X₁ (max X₂ X₃)) 0
  have hPP := hpp m A hA j C₀ R T w hT hw (ε / 2) (by positivity)
  set η : ℝ := min ε (1 / 2) with hη
  have hη0 : 0 < η := lt_min hε (by norm_num)
  set bound : ℝ → ℝ := fun X : ℝ =>
    16 / η ^ 2 * |K₁| * (((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ C₁) +
    16 * R ^ 2 / η ^ 2 * |K₁| * (((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ (C₁ + 2)) +
    4 * R / ε * (|K₃| * (A.H : ℝ) ^ 2 *
      (((cutoffY X : ℝ) ^ (-(1 / T X))) ^ 2 * Real.log X ^ (C₃ + |C₂| + 3)) +
      |K₂| * (Real.log X)⁻¹) +
    ∑ D ∈ (auxRange X).filter (fun D : ℤ => ¬ ∀ t ∈ Icc (-R) R,
        ‖primePowerSum A j (cutoffY X) (1 / T X) D (1 + (t : ℂ) * I) +
          ((A.κ j / 2 : ℝ) : ℂ) * Complex.log (1 + (t : ℂ) * I)‖ ≤ ε / 2), w X D with hbound
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have g1 := gap_tendsto T hT C₁
    have g2 := gap_tendsto T hT (C₁ + 2)
    have g3 := gap_tendsto T hT (C₃ + |C₂| + 3)
    have g4 : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    have := (((g1.const_mul (16 / η ^ 2 * |K₁|)).add
      (g2.const_mul (16 * R ^ 2 / η ^ 2 * |K₁|))).add
      (((g3.const_mul (|K₃| * (A.H : ℝ) ^ 2)).add (g4.const_mul |K₂|)).const_mul
        (4 * R / ε))).add hPP
    simp only [mul_zero, add_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hw] with X hwX
    exact Finset.sum_nonneg (fun D _ => hwX.1 D)
  filter_upwards [hw, eventually_ge_atTop X₄, eventually_ge_atTop (Real.exp 1),
    hT.1.eventually_ge_atTop 1] with X hwX hX4 hXe hT1
  obtain ⟨hX0, hY1, hYY, -, -⟩ := h₄ X hX4
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX0
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX0
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX0
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hL1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hL0 : 0 < Real.log X := by linarith
  set Y := cutoffY X with hYdef
  set a : ℝ := 1 / T X with hadef
  set L : ℝ := Real.log X with hLdef
  have hTpos : 0 < T X := by linarith
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [hadef, div_le_one hTpos]; exact hT1
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYle : ((Y : ℕ) : ℝ) ≤ X ^ (1 / 20 : ℝ) := by
    have : (Y : ℝ) ≤ ((Y * Y : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self Y
    linarith
  set y : ℝ := (Y : ℝ) ^ (-a) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hY0 _
  have hlYY0 : 0 ≤ Real.log ((Y * Y : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hlYY : Real.log ((Y * Y : ℕ) : ℝ) ≤ L := by
    have h1 : Real.log ((Y * Y : ℕ) : ℝ) ≤ Real.log (X ^ (1 / 20 : ℝ)) :=
      Real.log_le_log (by positivity) hYY
    rw [Real.log_rpow hXpos] at h1
    linarith
  have hlY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg _
  have hlY : Real.log (Y : ℝ) ≤ L := by
    have : Real.log (Y : ℝ) ≤ Real.log ((Y * Y : ℕ) : ℝ) :=
      Real.log_le_log hY0 (by exact_mod_cast Nat.le_mul_self Y)
    linarith
  set c : ℝ := L ^ (|C₂| + 1) with hcdef
  have hc0 : 0 < c := Real.rpow_pos_of_pos hL0 _
  -- the four mean squares
  have hM₁ := fun t : ℝ => ms_line (2 * A.H + 2) X _ (w X) (Y * Y) y
    (fun c' hc' => (h₁ X hX1 (w X) hwX (Y * Y) hYY y hy0.le c' hc').1)
    (tailCoef (A.lam j) ρ Y) a (fun n hn => tailCoef_lam_rho_le A hA j ρ hρ Y hY1 a ha0.le n hn) t
  have hM₁' := fun t : ℝ => ms_line (2 * A.H + 2) X _ (w X) (Y * Y)
    (a * Real.log ((Y * Y : ℕ) : ℝ) * y)
    (fun c' hc' => (h₁ X hX1 (w X) hwX (Y * Y) hYY (a * Real.log ((Y * Y : ℕ) : ℝ) * y)
      (by positivity) c' hc').1)
    (fun n : ℕ => -((a : ℂ) * I * (Real.log n : ℂ)) * tailCoef (A.lam j) ρ Y n) a
    (fun n hn => deriv_coef_le _ (Y * Y) _ y a ha0.le (fun n hn => tailCoef_supp _ _ Y n hn)
      (fun n hn => tailCoef_lam_rho_le A hA j ρ hρ Y hY1 a ha0.le n hn) n hn) t
  have hM₂ := fun t : ℝ => ms_line (A.H + 1) X _ (w X) Y 1
    (fun c' hc' => (h₂ X hX2 (w X) hwX Y hYle 1 zero_le_one c' hc').1)
    ρ a (fun n hn => rho_le_rpow A hA j ρ hρ a ha0.le n hn) t
  have hM₃ := fun t : ℝ => ms_line (A.H + 2) X _ (w X) (Y * Y) (A.H * Real.log Y * y)
    (fun c' hc' => (h₃ X hX3 (w X) hwX (Y * Y) hYY (A.H * Real.log Y * y) (by positivity)
      c' hc').1)
    (tailCoef (A.lam j) (lamB A j) Y) a
    (fun n hn => tailCoef_lam_lamB_le A hA j Y hY1 a ha0.le n hn) t
  have hb := bad_le A hA j ρ hρ X (w X) hwX.1 Y hY1 a ha0 ha1 R ε c hR hε hc0 _ _ _ _
    hM₁ hM₁' hM₂ hM₃
  refine hb.trans ?_
  simp only [hbound]
  -- the real inequalities
  have hLC1 : 0 ≤ L ^ C₁ := Real.rpow_nonneg hL0.le _
  have hLC2 : 0 ≤ L ^ C₂ := Real.rpow_nonneg hL0.le _
  have hLC3 : 0 ≤ L ^ C₃ := Real.rpow_nonneg hL0.le _
  have i1 : K₁ * y ^ 2 * L ^ C₁ / (η ^ 2 / 16) ≤ 16 / η ^ 2 * |K₁| * (y ^ 2 * L ^ C₁) := by
    rw [div_div_eq_mul_div, mul_comm _ (16 : ℝ), mul_div_assoc]
    have := le_abs_mul_of_nonneg K₁ (y ^ 2 * L ^ C₁) (by positivity)
    calc 16 * (K₁ * y ^ 2 * L ^ C₁ / η ^ 2) = 16 / η ^ 2 * (K₁ * (y ^ 2 * L ^ C₁)) := by ring
      _ ≤ 16 / η ^ 2 * (|K₁| * (y ^ 2 * L ^ C₁)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hL2 : L ^ (C₁ + 2) = L ^ C₁ * L ^ 2 := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  have i2 : 2 * R * (K₁ * (a * Real.log ((Y * Y : ℕ) : ℝ) * y) ^ 2 * L ^ C₁) /
      (η ^ 2 / (8 * R)) ≤ 16 * R ^ 2 / η ^ 2 * |K₁| * (y ^ 2 * L ^ (C₁ + 2)) := by
    have ha2 : (a * Real.log ((Y * Y : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      calc a * Real.log ((Y * Y : ℕ) : ℝ) ≤ 1 * L :=
            mul_le_mul ha1 hlYY hlYY0 zero_le_one
        _ = L := one_mul L
    have hk : K₁ * (a * Real.log ((Y * Y : ℕ) : ℝ) * y) ^ 2 * L ^ C₁ ≤
        |K₁| * (y ^ 2 * L ^ (C₁ + 2)) := by
      calc K₁ * (a * Real.log ((Y * Y : ℕ) : ℝ) * y) ^ 2 * L ^ C₁
          = K₁ * ((a * Real.log ((Y * Y : ℕ) : ℝ)) ^ 2 * y ^ 2 * L ^ C₁) := by ring
        _ ≤ |K₁| * ((a * Real.log ((Y * Y : ℕ) : ℝ)) ^ 2 * y ^ 2 * L ^ C₁) :=
            le_abs_mul_of_nonneg _ _ (by positivity)
        _ ≤ |K₁| * (L ^ 2 * y ^ 2 * L ^ C₁) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply mul_le_mul_of_nonneg_right _ hLC1
            exact mul_le_mul_of_nonneg_right ha2 (by positivity)
        _ = |K₁| * (y ^ 2 * L ^ (C₁ + 2)) := by rw [hL2]; ring
    rw [div_div_eq_mul_div]
    calc 2 * R * (K₁ * (a * Real.log ((Y * Y : ℕ) : ℝ) * y) ^ 2 * L ^ C₁) * (8 * R) / η ^ 2
        = 16 * R ^ 2 / η ^ 2 * (K₁ * (a * Real.log ((Y * Y : ℕ) : ℝ) * y) ^ 2 * L ^ C₁) := by
          ring
      _ ≤ 16 * R ^ 2 / η ^ 2 * (|K₁| * (y ^ 2 * L ^ (C₁ + 2))) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  have i3 : 2 * R * (c * (K₃ * (A.H * Real.log Y * y) ^ 2 * L ^ C₃) + K₂ * 1 ^ 2 * L ^ C₂ / c) /
      (ε / 2) ≤ 4 * R / ε * (|K₃| * (A.H : ℝ) ^ 2 * (y ^ 2 * L ^ (C₃ + |C₂| + 3)) +
        |K₂| * L⁻¹) := by
    have hH : (0 : ℝ) ≤ A.H := Nat.cast_nonneg _
    have hc3 : c * (K₃ * (A.H * Real.log Y * y) ^ 2 * L ^ C₃) ≤
        |K₃| * (A.H : ℝ) ^ 2 * (y ^ 2 * L ^ (C₃ + |C₂| + 3)) := by
      have hl2 : Real.log Y ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlY0 hlY 2
      have hexp : L ^ (C₃ + |C₂| + 3) = c * L ^ 2 * L ^ C₃ := by
        rw [hcdef, ← Real.rpow_two, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        congr 1; ring
      calc c * (K₃ * (A.H * Real.log Y * y) ^ 2 * L ^ C₃)
          = K₃ * (c * (A.H : ℝ) ^ 2 * Real.log Y ^ 2 * y ^ 2 * L ^ C₃) := by ring
        _ ≤ |K₃| * (c * (A.H : ℝ) ^ 2 * Real.log Y ^ 2 * y ^ 2 * L ^ C₃) :=
            le_abs_mul_of_nonneg _ _ (by positivity)
        _ ≤ |K₃| * (c * (A.H : ℝ) ^ 2 * L ^ 2 * y ^ 2 * L ^ C₃) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply mul_le_mul_of_nonneg_right _ hLC3
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = |K₃| * (A.H : ℝ) ^ 2 * (y ^ 2 * L ^ (C₃ + |C₂| + 3)) := by rw [hexp]; ring
    have hc2 : K₂ * 1 ^ 2 * L ^ C₂ / c ≤ |K₂| * L⁻¹ := by
      have hq : L ^ C₂ / c ≤ L⁻¹ := by
        rw [hcdef, ← Real.rpow_sub hL0, ← Real.rpow_neg_one]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        have := le_abs_self C₂
        linarith
      calc K₂ * 1 ^ 2 * L ^ C₂ / c = K₂ * (L ^ C₂ / c) := by ring
        _ ≤ |K₂| * (L ^ C₂ / c) := le_abs_mul_of_nonneg _ _ (by positivity)
        _ ≤ |K₂| * L⁻¹ := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    rw [div_div_eq_mul_div]
    calc 2 * R * (c * (K₃ * (A.H * Real.log Y * y) ^ 2 * L ^ C₃) + K₂ * 1 ^ 2 * L ^ C₂ / c) * 2 / ε
        = 4 * R / ε * (c * (K₃ * (A.H * Real.log Y * y) ^ 2 * L ^ C₃) +
            K₂ * 1 ^ 2 * L ^ C₂ / c) := by ring
      _ ≤ 4 * R / ε * (|K₃| * (A.H : ℝ) ^ 2 * (y ^ 2 * L ^ (C₃ + |C₂| + 3)) + |K₂| * L⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add hc3 hc2) (by positivity)
  linarith [i1, i2, i3]

end

end LogRatio

open LogRatio in
/-- **Round 3b, block F.** (5.3) at `z = 1`, (5.4) and the prime powers in the proof of
Proposition 5.1, assuming `PrimePowerTerms`. -/
theorem logRatio (hpp : PrimePowerTerms) : LogRatio := by
  intro m A hA j ρ hρ C₀ R T w hT hw ε hε
  have hR₁ : 0 < |R| + 1 := by positivity
  have h := logRatio_of_pos hpp m A hA j ρ hρ C₀ (|R| + 1) hR₁ T w hT hw ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hw] with X hwX
    exact Finset.sum_nonneg (fun D _ => hwX.1 D)
  · filter_upwards [hw] with X hwX
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro D hD
      simp only [Finset.mem_filter] at hD ⊢
      refine ⟨hD.1, fun hgood => hD.2 ⟨hgood.1, fun t ht => hgood.2 t ⟨?_, ?_⟩⟩⟩
      · linarith [ht.1, le_abs_self R]
      · linarith [ht.2, le_abs_self R]
    · intro D _ _
      exact hwX.1 D

end LocalSigns
