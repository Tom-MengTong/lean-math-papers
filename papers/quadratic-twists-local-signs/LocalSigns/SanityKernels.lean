import LocalSigns.Statements

/-!
# Kernel hypotheses for the two character sums

Both kernels use a real exponent in the estimate at zero.
-/

namespace LocalSigns.SharpSmooth

open LocalSigns Real Set Filter Topology Asymptotics MeasureTheory

noncomputable section

/-- The arithmetic data `λ = 1`. -/
def A1 : ArithData 1 where
  lam := fun _ _ => 1
  isReal := fun _ => True
  b := fun _ _ _ => 1
  H := 1
  κ := fun _ => 1


/-- The elementary fields of `ArithData.Hyp` for `λ = 1`. -/
example : (∀ j, A1.lam j 1 = 1) ∧
    (∀ j (a n : ℕ), Nat.Coprime a n → A1.lam j (a * n) = A1.lam j a * A1.lam j n) ∧
    (∀ j, A1.isReal j → ∀ n, (A1.lam j n).im = 0) ∧
    (∀ j (p ℓ : ℕ), p.Prime → 1 ≤ ℓ → ‖A1.b j p ℓ‖ ≤ A1.H) ∧
    (∀ j (p ℓ : ℕ), p.Prime → 1 ≤ ℓ →
      (ℓ : ℂ) * A1.lam j (p ^ ℓ) = ∑ s ∈ Finset.Icc 1 ℓ, A1.b j p s * A1.lam j (p ^ (ℓ - s))) :=
  ⟨fun _ => rfl, fun j a n _ => by simp [A1], fun j _ n => by simp [A1],
    fun j p ℓ _ _ => by simp [A1], fun j p ℓ _ _ => by simp [A1]⟩

def K1 : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator Real.sqrt
def K2 : ℝ → ℝ := fun t => Real.sqrt t * Real.exp (-t)

def W1 : KernelData 1 where
  r := fun _ => 2
  K := fun _ => ![K1, K2]
  K0 := fun _ _ => 0

lemma W1_comb (j : Fin 1) (c : Fin 2 → ℝ) (y : ℝ) :
    W1.comb j c y = c 0 * K1 y + c 1 * K2 y := by
  show ∑ l : Fin 2, c l * ![K1, K2] l y = _
  rw [Fin.sum_univ_two]; rfl

lemma W1_comb0 (j : Fin 1) (c : Fin 2 → ℝ) : W1.comb0 j c = 0 := by
  show ∑ l : Fin 2, c l * 0 = 0
  simp

lemma K1_eq {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : K1 y = Real.sqrt y := by
  simp [K1, Set.indicator_of_mem (show y ∈ Ioc (0:ℝ) 1 from ⟨h0, h1⟩)]

lemma K1_eq_zero {y : ℝ} (h1 : 1 < y) : K1 y = 0 := by
  simp [K1, Set.indicator_of_notMem (show y ∉ Ioc (0:ℝ) 1 from fun h => (not_le.2 h1) h.2)]

lemma sqrt_bigO (l : Filter ℝ) : (fun y : ℝ => Real.sqrt y) =O[l] fun y => y ^ (1/2 : ℝ) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun y => by rw [Real.sqrt_eq_rpow]; simp)

lemma K1_bot : K1 =O[𝓝[>] 0] fun y => y ^ (1/2 : ℝ) := by
  refine (sqrt_bigO _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with y hy
  exact (K1_eq hy.1 hy.2.le).symm

lemma K2_bot : K2 =O[𝓝[>] 0] fun y => y ^ (1/2 : ℝ) := by
  refine (IsBigO.of_bound 1 ?_).trans (sqrt_bigO _)
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [K2, norm_mul, Real.norm_eq_abs, one_mul]
  rw [abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by linarith [hy.out]))

lemma K1_top (B : ℝ) : K1 =O[atTop] fun y => y ^ (-B) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with y hy
  simp [K1_eq_zero hy]

lemma K2_top (B : ℝ) : K2 =O[atTop] fun y => y ^ (-B) := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop (show (0:ℝ) < 1 by norm_num) (-B - 1/2)).isBigO
  refine (((sqrt_bigO atTop).mul h1).congr' ?_ ?_)
  · filter_upwards with y
    simp [K2]
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [← Real.rpow_add hy]; congr 1; ring

lemma atZero_W1 : ∀ j l, ∃ ε : ℝ, 0 < ε ∧
    (fun y => W1.K j l y - W1.K0 j l) =O[𝓝[>] 0] fun y => y ^ ε := by
  intro j l
  refine ⟨1/2, by norm_num, ?_⟩
  change Fin 2 at l
  fin_cases l
  · simpa [W1] using K1_bot
  · simpa [W1] using K2_bot


lemma pos_W1 : ∀ j, 0 < W1.r j := fun _ => two_pos

lemma atTop_W1 : ∀ j l (B : ℝ), 0 < B → (W1.K j l) =O[atTop] fun y => y ^ (-B) := by
  intro j l B _
  change Fin 2 at l
  fin_cases l
  · exact K1_top B
  · exact K2_top B


lemma locBdd_W1 : ∀ j l (a b : ℝ), 0 < a → ∃ C, ∀ y ∈ Icc a b, |W1.K j l y| ≤ C := by
  intro j l a b ha
  change Fin 2 at l
  fin_cases l
  · refine ⟨1, fun y _ => ?_⟩
    show |K1 y| ≤ 1
    by_cases hy : y ∈ Ioc (0:ℝ) 1
    · rw [K1, Set.indicator_of_mem hy, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 hy.2
    · rw [K1, Set.indicator_of_notMem hy]; simp
  · refine ⟨Real.sqrt b, fun y hy => ?_⟩
    show |Real.sqrt y * Real.exp (-y)| ≤ Real.sqrt b
    rw [abs_of_nonneg (by positivity)]
    calc Real.sqrt y * Real.exp (-y) ≤ Real.sqrt y * 1 :=
          mul_le_mul_of_nonneg_left (exp_le_one_iff.2 (by linarith [hy.1])) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt b := by rw [mul_one]; exact Real.sqrt_le_sqrt hy.2


lemma pwc_K1 : PiecewiseContinuousOnPos K1 := by
  refine ⟨{1}, by simp, fun a b _ => (Set.finite_singleton 1).inter_of_left _, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≠ 1 := hx.2
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne hx1 with h | h
    · have : K1 =ᶠ[𝓝 x] Real.sqrt := by
        filter_upwards [Ioo_mem_nhds hx0 h] with y hy
        exact K1_eq hy.1 hy.2.le
      exact (Real.continuous_sqrt.continuousAt).congr this.symm
    · have : K1 =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        exact K1_eq_zero hy
      exact continuousAt_const.congr this.symm
  · intro e he
    rw [Set.mem_singleton_iff] at he; subst he
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · have : K1 =ᶠ[𝓝[<] 1] Real.sqrt := by
        filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with y hy
        exact K1_eq hy.1 hy.2.le
      refine Tendsto.congr' this.symm ?_
      simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    · have : K1 =ᶠ[𝓝[>] 1] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact K1_eq_zero hy
      exact tendsto_const_nhds.congr' this.symm

lemma pwc_K2 : PiecewiseContinuousOnPos K2 :=
  ⟨∅, by simp, fun _ _ _ => by simp,
    (Real.continuous_sqrt.mul (Real.continuous_exp.comp continuous_neg)).continuousOn, by simp⟩

lemma pwc_W1 : ∀ j l, PiecewiseContinuousOnPos (W1.K j l) := by
  intro j l
  change Fin 2 at l
  fin_cases l
  · exact pwc_K1
  · exact pwc_K2


lemma indep_W1 : ∀ j (c : Fin (W1.r j) → ℝ),
    (W1.comb j c =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] 0) → c = 0 := by
  intro j c h
  change Fin 2 → ℝ at c
  have key : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioi 0 → volume s ≠ 0 →
      ∃ y ∈ s, c 0 * K1 y + c 1 * K2 y = 0 := by
    intro s hsm hs hvol
    have : (ae (volume.restrict s)).NeBot := ae_restrict_neBot.2 hvol
    obtain ⟨y, hy1, hy2⟩ :=
      ((ae_restrict_mem hsm).and (ae_restrict_of_ae_restrict_of_subset hs h)).exists
    exact ⟨y, hy1, by rw [← W1_comb j c y]; simpa using hy2⟩
  obtain ⟨y, hy, hy0⟩ := key (Ioi 1) measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) (by simp)
  have hy1 : (1:ℝ) < y := hy
  rw [K1_eq_zero hy1, mul_zero, zero_add, K2] at hy0
  have hc1 : c 1 = 0 := by
    have : Real.sqrt y * Real.exp (-y) ≠ 0 := by positivity
    exact (mul_eq_zero.1 hy0).resolve_right this
  obtain ⟨z, hz, hz0⟩ := key (Ioo 0 1) measurableSet_Ioo Ioo_subset_Ioi_self (by simp)
  rw [K1_eq hz.1 hz.2.le, hc1, zero_mul, add_zero] at hz0
  have hc0 : c 0 = 0 := (mul_eq_zero.1 hz0).resolve_right (Real.sqrt_pos.2 hz.1).ne'
  funext l; fin_cases l
  · exact hc0
  · exact hc1


/-- (2.6) for the §3.3 data: `⌈(κ - 1)/2⌉ = 0`, and the continued Mellin transform of every
combination is analytic at 0. -/
lemma threshold_W1 : ∀ j (c : Fin (W1.r j) → ℝ), c ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    W1.mellinCont j c =ᶠ[𝓝[≠] 0] fun s => s ^ ⌈(A1.κ j - 1) / 2⌉ * g s := by
  intro j c _
  change Fin 2 → ℝ at c
  set g : ℝ → ℝ := fun y => c 0 * K1 y + c 1 * K2 y with hg
  have hf : W1.mellinCont j c = mellin (fun y => ((g y : ℝ) : ℂ)) := by
    funext s
    simp only [KernelData.mellinCont, W1_comb, W1_comb0, zero_mul, sub_zero,
      Complex.ofReal_zero, zero_div, add_zero, hg]
  have hloc : LocallyIntegrable g := by
    have h1 : LocallyIntegrable K1 :=
      (Real.continuous_sqrt.locallyIntegrable).indicator measurableSet_Ioc
    have h2 : LocallyIntegrable K2 :=
      (Real.continuous_sqrt.mul (Real.continuous_exp.comp continuous_neg)).locallyIntegrable
    exact (h1.smul (c 0)).add (h2.smul (c 1))
  have hfc : LocallyIntegrableOn (fun y => ((g y : ℝ) : ℂ)) (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _ hk
    exact (hloc.integrableOn_isCompact hk).ofReal
  have htop : (fun y => ((g y : ℝ) : ℂ)) =O[atTop] (· ^ (-(1:ℝ))) :=
    Complex.isBigO_ofReal_left.mpr (((K1_top 1).const_mul_left (c 0)).add ((K2_top 1).const_mul_left (c 1)))
  have hbot : (fun y => ((g y : ℝ) : ℂ)) =O[𝓝[>] 0] (· ^ (-(-1/2 : ℝ))) := by
    refine (Complex.isBigO_ofReal_left.mpr ((K1_bot.const_mul_left (c 0)).add
      (K2_bot.const_mul_left (c 1)))).congr_right fun y => ?_
    norm_num
  have hd : DifferentiableOn ℂ (mellin (fun y => ((g y : ℝ) : ℂ))) (Metric.ball 0 (1/4)) := by
    intro s hs
    have hs' : ‖s‖ < 1/4 := by simpa using hs
    have hre := Complex.abs_re_le_norm s
    refine (mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1/2) hfc htop ?_ hbot ?_)
      |>.differentiableWithinAt
    · linarith [(abs_le.1 hre).2]
    · linarith [(abs_le.1 hre).1]
  have han : AnalyticAt ℂ (W1.mellinCont j c) 0 := by
    rw [hf]; exact hd.analyticAt (Metric.ball_mem_nhds 0 (by norm_num))
  have hq0 : ⌈(A1.κ j - 1) / 2⌉ = 0 := by simp [A1]
  refine ⟨W1.mellinCont j c, han, Filter.Eventually.of_forall fun s => ?_⟩
  simp [hq0]

/-- **The kernel hypotheses of Theorem 2.1 hold for the data of §3.3.** -/
theorem kernelHyp : KernelData.Hyp A1 W1 :=
  ⟨pos_W1, locBdd_W1, pwc_W1, atZero_W1, fun j l B hB => atTop_W1 j l B hB, indep_W1,
    threshold_W1⟩

end

end LocalSigns.SharpSmooth
