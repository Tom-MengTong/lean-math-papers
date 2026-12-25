import LocalSigns.Stage5

set_option autoImplicit false

/-!
# Round 5a, block R: coordinates (`Coords.lean`)

`DirichletInverseExists`, `LocalZIntegrable`, `CoordRelation` of `Interfaces5a.lean`.
(`ThresholdOrder` and `SignsToChanges` are in `SignsTools.lean`.)
-/

namespace LocalSigns

open Complex Real MeasureTheory Set Filter Topology Classical

noncomputable section

namespace Coords

/-! ## The Dirichlet inverse -/

/-- `ρ(n) = 1` for `n ≤ 1`, and `ρ(n) = -∑_{e ∣ n, e < n} λ(n/e) ρ(e)` for `n > 1`. -/
def dirInv (lam : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 1 else
    -∑ e ∈ n.properDivisors.attach, lam (n / e.1) * dirInv lam e.1
termination_by n
decreasing_by exact (Nat.mem_properDivisors.1 e.2).2

lemma dirInv_eq (lam : ℕ → ℂ) (n : ℕ) : dirInv lam n =
    if n ≤ 1 then 1 else -∑ e ∈ n.properDivisors, lam (n / e) * dirInv lam e := by
  rw [dirInv]
  split_ifs
  · rfl
  · rw [Finset.sum_attach n.properDivisors (fun e : ℕ => lam (n / e) * dirInv lam e)]

lemma isDirichletInverse_dirInv (lam : ℕ → ℂ) (h1 : lam 1 = 1) :
    IsDirichletInverse lam (dirInv lam) := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hsum : (∑ d ∈ n.divisors, lam d * dirInv lam (n / d)) =
      ∑ d ∈ n.divisors, lam (n / d) * dirInv lam d := by
    rw [← Nat.sum_div_divisors n (fun d : ℕ => lam (n / d) * dirInv lam d)]
    refine Finset.sum_congr rfl fun (d : ℕ) (hd : d ∈ n.divisors) => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn0]
  rw [hsum, ← Nat.insert_self_properDivisors hn0,
    Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self (by omega), h1, one_mul]
  rw [dirInv_eq]
  split_ifs with h₁ h₂ h₂
  · subst h₂
    simp
  · omega
  · omega
  · ring

lemma dirInv_im (lam : ℕ → ℂ) (hl : ∀ n : ℕ, (lam n).im = 0) (n : ℕ) :
    (dirInv lam n).im = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [dirInv_eq]
    split_ifs
    · simp
    · rw [Complex.neg_im, Complex.im_sum]
      rw [Finset.sum_eq_zero fun (e : ℕ) (he : e ∈ n.properDivisors) => by
        rw [Complex.mul_im, hl, ih e (Nat.mem_properDivisors.1 he).2]
        ring]
      simp

end Coords

open Coords in
theorem dirichletInverseExists : DirichletInverseExists := by
  intro m A hA j
  exact ⟨dirInv (A.lam j), isDirichletInverse_dirInv _ (hA.one j),
    fun (hj : A.isReal j) => dirInv_im _ (hA.real j hj)⟩

/-! ## Local integrability of the coordinates -/

namespace Coords

variable {m : ℕ}

/-- `|K(y)| ≤ C y^{-M}` for all `y ≥ x₁ > 0`. -/
lemma comb_bound_from {W : KernelData m} (hW : W.AnalyticHyp) (j : Fin m) (c : Fin (W.r j) → ℝ)
    (M : ℕ) (hM : 0 < M) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, x₁ ≤ y → |W.comb j c y| ≤ C * (y ^ M)⁻¹ := by
  obtain ⟨C, y₀, hC0, hy₀, hC⟩ := Transform.comb_bound hW j c hM
  choose Cl hCl using fun l : Fin (W.r j) => hW.locBdd j l x₁ y₀ hx₁
  set S : ℝ := ∑ l : Fin (W.r j), |c l| * |Cl l| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun (l : Fin (W.r j)) _ => by positivity
  refine ⟨C + S * y₀ ^ M, by positivity, fun (y : ℝ) (hy : x₁ ≤ y) => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le hx₁ hy
  have hinv : 0 ≤ (y ^ M)⁻¹ := by positivity
  by_cases hyy : y₀ ≤ y
  · calc |W.comb j c y| ≤ C * (y ^ M)⁻¹ := hC y hyy
      _ ≤ (C + S * y₀ ^ M) * (y ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hinv
  · have hyy' : y ≤ y₀ := (lt_of_not_ge hyy).le
    have hmem : y ∈ Icc x₁ y₀ := ⟨hy, hyy'⟩
    have h1 : |W.comb j c y| ≤ S := by
      unfold KernelData.comb
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun (l : Fin (W.r j)) _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hCl l y hmem).trans (le_abs_self _)) (abs_nonneg _)
    have h2 : 1 ≤ y₀ ^ M * (y ^ M)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div (pow_pos hy0 M)).2 (pow_le_pow_left₀ hy0.le hyy' M)
    calc |W.comb j c y| ≤ S := h1
      _ ≤ S * (y₀ ^ M * (y ^ M)⁻¹) := le_mul_of_one_le_right hS0 h2
      _ ≤ (C + S * y₀ ^ M) * (y ^ M)⁻¹ := by
          have : 0 ≤ C * (y ^ M)⁻¹ := mul_nonneg hC0.le hinv
          nlinarith

/-- The summands of `U_{j,K,χ}(x)` are `O(n^{-2})`, uniformly in `x ≥ x₁ > 0`. -/
lemma uTerm_norm_le {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (hW : W.AnalyticHyp) (c : Fin (W.r j) → ℝ) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∃ B : ℝ, ∀ χ : ℕ → ℤ, (∀ n : ℕ, |χ n| ≤ 1) → ∀ x : ℝ, x₁ ≤ x → ∀ n : ℕ,
      ‖Transform.uTerm A W j c χ x (n + 1)‖ ≤ B * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := comb_bound_from hW j c (A.H + 3) (by omega) hx₁
  refine ⟨C * (x₁ ^ (A.H + 3))⁻¹, fun (χ : ℕ → ℤ) (hχ : ∀ n : ℕ, |χ n| ≤ 1) (x : ℝ)
    (hx : x₁ ≤ x) (n : ℕ) => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le hx₁ hx
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hnx : x₁ ≤ ((n + 1 : ℕ) : ℝ) * x := by nlinarith
  have h := Transform.uTerm_bound hA j c hχ hC hx0 (n := n + 1) (by omega) hnx
  refine h.trans ?_
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have heq : ((n + 1 : ℕ) : ℝ) ^ (A.H + 1) / ((n + 1 : ℕ) : ℝ) ^ (A.H + 3) =
      1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [heq]
  gcongr

/-- `U_{j,K,χ}(x)` is bounded uniformly in `x ≥ x₁ > 0` and `|χ| ≤ 1`. -/
lemma combSum_bound {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (hW : W.AnalyticHyp) (c : Fin (W.r j) → ℝ) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ∃ B : ℝ, ∀ χ : ℕ → ℤ, (∀ n : ℕ, |χ n| ≤ 1) → ∀ x : ℝ, x₁ ≤ x →
      ‖combSum A W j c χ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := uTerm_norm_le hA j hW c hx₁
  refine ⟨B * Transform.zeta2, fun (χ : ℕ → ℤ) (hχ : ∀ n : ℕ, |χ n| ≤ 1) (x : ℝ)
    (hx : x₁ ≤ x) => ?_⟩
  rw [Transform.combSum_eq]
  exact tsum_of_norm_bounded (Transform.summable_zeta2.hasSum.mul_left B) (hB χ hχ x hx)

/-- `localZ` is measurable, for any `ρ` and `Y`. -/
lemma measurable_localZ {A : ArithData m} (hA : A.Hyp) {W : KernelData m} (hW : W.AnalyticHyp)
    (j : Fin m) (c : Fin (W.r j) → ℝ) (q : ℤ) (ρ : ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ) :
    Measurable (localZ A W j c q ρ Y T D) := by
  unfold localZ
  refine measurable_const.mul ?_
  have hfun : (fun v : ℝ => combSum A W j c (fun n : ℕ => kronecker D n) (Real.exp (-(v * T)))) =
      fun v : ℝ => ∑' n : ℕ, Transform.uTerm A W j c (fun n : ℕ => kronecker D n)
        (Real.exp (-(v * T))) (n + 1) :=
    funext fun (v : ℝ) => Transform.combSum_eq _ _ _ _ _ _
  rw [hfun]
  refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) (v : ℝ) => ∑ n ∈ Finset.range N,
    Transform.uTerm A W j c (fun n : ℕ => kronecker D n) (Real.exp (-(v * T))) (n + 1))
    (fun (N : ℕ) => ?_) ?_
  · refine Finset.measurable_fun_sum _ fun (n : ℕ) _ => ?_
    unfold Transform.uTerm
    exact measurable_const.mul
      (Transform.measurable_comb_comp hW j c (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) T)
  · rw [tendsto_pi_nhds]
    intro v
    exact (Transform.summable_uTerm hA j hW c (fun (n : ℕ) => kronecker_abs_le_one D n)
      (Real.exp_pos _)).hasSum.tendsto_sum_nat

end Coords

open Coords in
theorem localZIntegrable : LocalZIntegrable := by
  intro m A W hA hW j c q ρ Y T D hT φ hφ
  obtain ⟨R, hR⟩ := hφ.2.isCompact.bddAbove
  have hx₁ : 0 < Real.exp (-(R * T)) := Real.exp_pos _
  obtain ⟨B, hB⟩ := combSum_bound hA j hW c hx₁
  set K : ℝ := ‖((T ^ (1 + q) : ℝ) : ℂ) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ)‖ * B with hK
  have hφc : Continuous φ := hφ.1.continuous
  refine Integrable.mono' ((hφc.integrable_of_hasCompactSupport hφ.2).norm.const_mul K) ?_ ?_
  · exact ((measurable_localZ hA hW j c q ρ Y T D).mul
      (Complex.measurable_ofReal.comp hφc.measurable)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun (v : ℝ) => ?_
    by_cases hv : φ v = 0
    · simp [hv]
    · have hvR : v ≤ R := hR (subset_tsupport φ hv)
      have hx : Real.exp (-(R * T)) ≤ Real.exp (-(v * T)) := Real.exp_le_exp.2 (by nlinarith)
      calc ‖localZ A W j c q ρ Y T D v * (φ v : ℂ)‖ =
            ‖((T ^ (1 + q) : ℝ) : ℂ) * dirPoly Y ρ D ((1 / T : ℝ) : ℂ)‖ *
              ‖combSum A W j c (fun n : ℕ => kronecker D n) (Real.exp (-(v * T)))‖ * ‖φ v‖ := by
            unfold localZ
            rw [norm_mul, norm_mul, Complex.norm_real]
        _ ≤ K * ‖φ v‖ := by
            rw [hK]
            gcongr
            exact hB _ (fun (n : ℕ) => kronecker_abs_le_one D n) _ hx

/-! ## The directions in the coordinates -/

namespace Coords

variable {m : ℕ}

/-- `B_λ(t)` is real when `ρ` is real and `t` is real. -/
lemma dirPoly_im_eq_zero (Y : ℕ) (ρ : ℕ → ℂ) (D : ℤ) (t : ℝ)
    (hρ : ∀ n : ℕ, (ρ n).im = 0) : (dirPoly Y ρ D (t : ℂ)).im = 0 := by
  unfold dirPoly
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun (n : ℕ) _ => ?_
  have hpow : (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ)) = (((n : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hρn : ρ n = ((ρ n).re : ℂ) := by
    apply Complex.ext <;> simp [hρ n]
  rw [hpow, hρn]
  have : ((ρ n).re : ℂ) * ((kronecker D n : ℤ) : ℂ) / (((n : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) =
      (((ρ n).re * (kronecker D n : ℝ) / (n : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_im]

/-- The series of `kernelSum` converges at `x > 0`. -/
lemma kernelSum_summable {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (hW : W.AnalyticHyp) (l : Fin (W.r j)) {χ : ℕ → ℤ} (hχ : ∀ n : ℕ, |χ n| ≤ 1) {x : ℝ}
    (hx : 0 < x) : Summable (fun n : ℕ => A.lam j (n + 1) * (χ (n + 1) : ℂ) /
      (Real.sqrt (n + 1 : ℝ) : ℂ) * (W.K j l ((n + 1 : ℝ) * x) : ℂ)) := by
  have h := Transform.summable_uTerm hA j hW (Pi.single l 1) hχ hx
  convert h using 2 with n
  unfold Transform.uTerm KernelData.comb
  simp [Pi.single_apply]

/-- `U_{j, ∑ c_l K_l, χ} = ∑ c_l U_{j, K_l, χ}` at `x > 0`. -/
lemma combSum_eq_sum {A : ArithData m} (hA : A.Hyp) (j : Fin m) {W : KernelData m}
    (hW : W.AnalyticHyp) {χ : ℕ → ℤ} (hχ : ∀ n : ℕ, |χ n| ≤ 1) {x : ℝ} (hx : 0 < x)
    (c : Fin (W.r j) → ℝ) :
    combSum A W j c χ x = ∑ l : Fin (W.r j), (c l : ℂ) * kernelSum A W j l χ x := by
  unfold combSum kernelSum
  have h : ∀ n : ℕ, A.lam j (n + 1) * (χ (n + 1) : ℂ) / (Real.sqrt (n + 1 : ℝ) : ℂ) *
      (W.comb j c ((n + 1 : ℝ) * x) : ℂ) = ∑ l : Fin (W.r j), (c l : ℂ) *
        (A.lam j (n + 1) * (χ (n + 1) : ℂ) / (Real.sqrt (n + 1 : ℝ) : ℂ) *
          (W.K j l ((n + 1 : ℝ) * x) : ℂ)) := by
    intro n
    unfold KernelData.comb
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun (l : Fin (W.r j)) _ => by ring
  rw [tsum_congr h, Summable.tsum_finsetSum fun (l : Fin (W.r j)) _ =>
    (kernelSum_summable hA j hW l hχ hx).mul_left _]
  exact Finset.sum_congr rfl fun (l : Fin (W.r j)) _ => tsum_mul_left

end Coords

open Coords in
theorem coordRelation : CoordRelation := by
  intro m A W hA hW b q ρ hb hρ Y T D hT hB u hu
  have hinv : ∀ j : Fin m, (Matrix.of (b j))⁻¹ * Matrix.of (b j) = 1 := fun (j : Fin m) =>
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_row_iff_isUnit.1 (hb j)))
  have hTq : ∀ k : ℤ, ((T ^ k : ℝ) : ℂ) ≠ 0 := fun (k : ℤ) => by
    exact_mod_cast zpow_ne_zero k hT.ne'
  let c : (j : Fin m) → Fin (W.r j) → ℂ := fun (j : Fin m) (l : Fin (W.r j)) =>
    (dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ))⁻¹ * (((T ^ (1 + q j l) : ℝ) : ℂ))⁻¹ *
      ∑ l' : Fin (W.r j), u j l' * (((Matrix.of (b j))⁻¹ l' l : ℝ) : ℂ)
  have hkey : ∀ (j : Fin m) (l'' : Fin (W.r j)), ∑ l : Fin (W.r j),
      c j l * (((T ^ (1 + q j l) : ℝ) : ℂ) * dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ)) *
        (b j l l'' : ℂ) = u j l'' := by
    intro j l''
    have h1 : ∀ l : Fin (W.r j), c j l * (((T ^ (1 + q j l) : ℝ) : ℂ) *
        dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ)) =
        ∑ l' : Fin (W.r j), u j l' * (((Matrix.of (b j))⁻¹ l' l : ℝ) : ℂ) := by
      intro l
      calc c j l * (((T ^ (1 + q j l) : ℝ) : ℂ) * dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ))
          = ((dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ))⁻¹ * dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ)) *
            ((((T ^ (1 + q j l) : ℝ) : ℂ))⁻¹ * ((T ^ (1 + q j l) : ℝ) : ℂ)) *
            ∑ l' : Fin (W.r j), u j l' * (((Matrix.of (b j))⁻¹ l' l : ℝ) : ℂ) := by
            simp only [c]
            ring
        _ = _ := by
            rw [inv_mul_cancel₀ (hB j), inv_mul_cancel₀ (hTq _)]
            ring
    have h2 : ∀ l' : Fin (W.r j), ∑ l : Fin (W.r j),
        u j l' * (((Matrix.of (b j))⁻¹ l' l : ℝ) : ℂ) * (b j l l'' : ℂ) =
        u j l' * (if l' = l'' then 1 else 0) := by
      intro l'
      have h3 := congrFun (congrFun (hinv j) l') l''
      rw [Matrix.mul_apply, Matrix.one_apply] at h3
      simp only [Matrix.of_apply] at h3
      calc ∑ l : Fin (W.r j), u j l' * (((Matrix.of (b j))⁻¹ l' l : ℝ) : ℂ) * (b j l l'' : ℂ)
          = u j l' * ((∑ l : Fin (W.r j), (Matrix.of (b j))⁻¹ l' l * b j l l'' : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun (l : Fin (W.r j)) _ => by push_cast; ring
        _ = u j l' * (if l' = l'' then 1 else 0) := by
            rw [h3]
            split_ifs <;> simp
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [h2]
    simp
  have hc_real : c ∈ coeffSpace A.isReal W.r := by
    show ∀ j : Fin m, A.isReal j → ∀ l : Fin (W.r j), (c j l).im = 0
    intro j hj l
    have hBim : (dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ)).im = 0 :=
      dirPoly_im_eq_zero Y (ρ j) D (1 / T) (hρ j hj)
    have huj : ∀ l' : Fin (W.r j), (u j l').im = 0 := hu j hj
    have hS : (∑ l' : Fin (W.r j), u j l' * (((Matrix.of (b j))⁻¹ l' l : ℝ) : ℂ)).im = 0 := by
      rw [Complex.im_sum]
      simp [huj]
    have hBinv : ((dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ))⁻¹).im = 0 := by
      rw [Complex.inv_im, hBim]
      simp
    have hTinv : ((((T ^ (1 + q j l) : ℝ) : ℂ))⁻¹).im = 0 := by
      rw [Complex.inv_im, Complex.ofReal_im]
      simp
    simp only [c]
    rw [Complex.mul_im, Complex.mul_im, hS, hBinv, hTinv]
    ring
  refine ⟨c, hc_real, ⟨fun (hc : c = 0) => ?_, fun (hu0 : u = 0) => ?_⟩, fun (v : ℝ) => ?_⟩
  · funext j l''
    rw [← hkey j l'']
    simp [hc]
  · funext j l
    simp [c, hu0]
  · have hx : 0 < Real.exp (-(v * T)) := Real.exp_pos _
    unfold dirComb
    refine Finset.sum_congr rfl fun (j : Fin m) _ => ?_
    simp only [localZ]
    rw [← Complex.re_sum, ← Complex.re_sum]
    congr 1
    simp only [combSum_eq_sum hA j hW (χ := fun n : ℕ => kronecker D n)
      (fun (n : ℕ) => kronecker_abs_le_one D n) hx]
    calc ∑ l'' : Fin (W.r j), u j l'' * kernelSum A W j l'' (fun n : ℕ => kronecker D n)
          (Real.exp (-(v * T)))
        = ∑ l'' : Fin (W.r j), (∑ l : Fin (W.r j), c j l * (((T ^ (1 + q j l) : ℝ) : ℂ) *
            dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ)) * (b j l l'' : ℂ)) *
            kernelSum A W j l'' (fun n : ℕ => kronecker D n) (Real.exp (-(v * T))) := by
          simp_rw [hkey]
      _ = _ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun (l : Fin (W.r j)) _ =>
            Finset.sum_congr rfl fun (l'' : Fin (W.r j)) _ => by ring

end

end LocalSigns
