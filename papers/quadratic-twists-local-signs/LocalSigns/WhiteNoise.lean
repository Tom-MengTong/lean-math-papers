import LocalSigns.Interfaces3

/-!
# White noise: Gaussian-process structure, existence, independence

Round 3a of stage 3, block A. Proves the three white-noise targets of
`Interfaces3.lean`:

* `whiteNoiseGaussianProcess : WhiteNoiseGaussianProcess`. From the field `IsWhiteNoise.gauss`
  (laws of finite sums with coefficient 1) we get the second moments `E[W a f · W b g] =
  δ_{ab} ∫ f g` (polarization with two summands), then almost sure linearity (a linear
  combination whose kernels cancel has second moment `∫ (∑ c_i f_i)² = 0`), the covariances, and
  the Gaussian-process property (every linear functional of a finite vector of values is almost
  surely a coefficient-1 sum, hence Gaussian).
* `whiteNoiseExists : WhiteNoiseExists`. Take a Hilbert basis `(e_j)_{j ∈ w}` of `L²((0,∞))`
  (`exists_hilbertBasis`; no separability is needed), independent standard Gaussians
  `ξ_{a,j}` (`a : Fin K`, `j ∈ w`) as the coordinates of `Measure.infinitePi`, and the linear
  isometries `T_a : L²((0,∞)) → L²(Ω)`, `T_a x = ∑_j ⟨x, e_j⟩ ξ_{a,j}`. Then `W a f` is the
  (strongly measurable) representative of `T_a f` for `f ∈ L²((0,∞))`, and `0` otherwise.
  Gaussianity: the centered Gaussian elements of `L²(Ω)` form a closed set (characteristic
  functions converge along `L²` limits) containing the span of the `ξ`'s; the ranges of `T_a`
  and `T_b` are orthogonal for `a ≠ b`.
* `whiteNoiseIndep : WhiteNoiseIndep`. Restrict the Gaussian process to `S ⊕ T` and apply
  `IsGaussianProcess.indepFun_of_covariance_eq_zero`.

All three targets are proved; nothing remains.
-/

namespace LocalSigns

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace WhiteNoise

/-! ### Generalities -/

/-- `∫ (∑ d_i g_i)² = ∑_{i,k} d_i d_k ∫ g_i g_k` for square-integrable `g_i`. -/
theorem integral_sq_sum {α : Type*} [MeasurableSpace α] (ρ : Measure α) {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (g : ι → α → ℝ) (hg : ∀ i : ι, MemLp (g i) 2 ρ) :
    ∫ x : α, (∑ i : ι, d i * g i x) ^ 2 ∂ρ =
      ∑ i : ι, ∑ k : ι, d i * d k * ∫ x : α, g i x * g k x ∂ρ := by
  have hpt : ∀ x : α, (∑ i : ι, d i * g i x) ^ 2 =
      ∑ i : ι, ∑ k : ι, d i * d k * (g i x * g k x) := by
    intro (x : α)
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun (i : ι) _ => Finset.sum_congr rfl fun (k : ι) _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun (i : ι) _ => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun (k : ι) _ => integral_const_mul _ _
    · intro (k : ι) _
      exact ((hg i).integrable_mul (hg k)).const_mul _
  · intro (i : ι) _
    exact integrable_finsetSum _ fun (k : ι) _ => ((hg i).integrable_mul (hg k)).const_mul _

/-- Moments of a centered real Gaussian. -/
theorem moments_of_hasLaw {α : Type*} [MeasurableSpace α] {ρ : Measure α} {X : α → ℝ}
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) ρ) :
    MemLp X 2 ρ ∧ ρ[X] = 0 ∧ ∫ x : α, X x ^ 2 ∂ρ = v := by
  have hm : MemLp X 2 ρ := hX.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hint : ρ[X] = 0 := by rw [hX.integral_eq, integral_id_gaussianReal]
  refine ⟨hm, hint, ?_⟩
  rw [← variance_of_integral_eq_zero hX.aemeasurable hint, hX.variance_eq,
    variance_id_gaussianReal]

theorem integral_self_mul_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ u in Ioi (0 : ℝ), f u * f u :=
  integral_nonneg fun u : ℝ => mul_self_nonneg (f u)

/-! ### Consequences of `IsWhiteNoise` -/

section Consequences

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {W : Fin K → (ℝ → ℝ) → Ω → ℝ}

/-- `gauss` with `n = 0` says that `μ` is a probability measure. -/
theorem isProbabilityMeasure_of_isWhiteNoise (hW : IsWhiteNoise μ K W) :
    IsProbabilityMeasure μ :=
  (hW.gauss 0 Fin.elim0 Fin.elim0 (fun i : Fin 0 => i.elim0)).isProbabilityMeasure

theorem hasLaw_W (hW : IsWhiteNoise μ K W) (a : Fin K) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasLaw (W a f) (gaussianReal 0 (Real.toNNReal (∫ u in Ioi (0 : ℝ), f u * f u))) μ := by
  have h := hW.gauss 1 (fun _ : Fin 1 => a) (fun _ : Fin 1 => f) (fun _ : Fin 1 => hf)
  simpa using h

theorem memLp_W (hW : IsWhiteNoise μ K W) (a : Fin K) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) : MemLp (W a f) 2 μ :=
  (moments_of_hasLaw (hasLaw_W hW a f hf)).1

theorem integral_W (hW : IsWhiteNoise μ K W) (a : Fin K) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) : μ[W a f] = 0 :=
  (moments_of_hasLaw (hasLaw_W hW a f hf)).2.1

/-- Second moments, by polarization from the laws of `W a f`, `W b g` and `W a f + W b g`. -/
theorem integral_W_mul (hW : IsWhiteNoise μ K W) (a b : Fin K) (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ x : Ω, W a f x * W b g x ∂μ = if a = b then ∫ u in Ioi (0 : ℝ), f u * g u else 0 := by
  obtain ⟨hmX, -, hsX⟩ := moments_of_hasLaw (hasLaw_W hW a f hf)
  obtain ⟨hmY, -, hsY⟩ := moments_of_hasLaw (hasLaw_W hW b g hg)
  have h2 := hW.gauss 2 ![a, b] ![f, g] (by intro (i : Fin 2); fin_cases i <;> simpa)
  obtain ⟨-, -, hs2⟩ := moments_of_hasLaw h2
  have hexp := integral_sq_sum μ (fun _ : Fin 2 => (1 : ℝ))
    (fun i : Fin 2 => W (![a, b] i) (![f, g] i))
    (by intro (i : Fin 2); fin_cases i; exacts [hmX, hmY])
  have hexpν := integral_sq_sum (volume.restrict (Ioi (0 : ℝ))) (fun _ : Fin 2 => (1 : ℝ))
    ![f, g] (by intro (i : Fin 2); fin_cases i; exacts [hf, hg])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    Matrix.cons_val_fin_one] at hexp hexpν hs2
  have hff := integral_self_mul_nonneg f
  have hgg := integral_self_mul_nonneg g
  have hgf : ∫ u in Ioi (0 : ℝ), g u * f u = ∫ u in Ioi (0 : ℝ), f u * g u := by
    simp_rw [mul_comm (g _) (f _)]
  have hWgf : ∫ x : Ω, W b g x * W a f x ∂μ = ∫ x : Ω, W a f x * W b g x ∂μ := by
    simp_rw [mul_comm (W b g _) (W a f _)]
  rw [Real.coe_toNNReal _ hff] at hsX
  rw [Real.coe_toNNReal _ hgg] at hsY
  have hsq : ∀ x : Ω, W a f x * W a f x = W a f x ^ 2 := fun x : Ω => (sq _).symm
  have hsq' : ∀ x : Ω, W b g x * W b g x = W b g x ^ 2 := fun x : Ω => (sq _).symm
  simp only [hsq, hsq', hsX, hsY, hWgf] at hexp
  by_cases hab : a = b
  · subst hab
    have hnn : 0 ≤ (∫ u in Ioi (0 : ℝ), f u * f u) + (∫ u in Ioi (0 : ℝ), f u * g u) +
        ((∫ u in Ioi (0 : ℝ), g u * f u) + ∫ u in Ioi (0 : ℝ), g u * g u) := by
      rw [← hexpν]; positivity
    simp only [↓reduceIte] at hs2 ⊢
    rw [Real.coe_toNNReal _ (by linarith)] at hs2
    linarith
  · have hba : ¬ b = a := fun h : b = a => hab h.symm
    simp only [hab, hba, ↓reduceIte, add_zero, zero_add] at hs2 ⊢
    rw [Real.coe_toNNReal _ (by linarith)] at hs2
    linarith

theorem covariance_W (hW : IsWhiteNoise μ K W) (a b : Fin K) (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    cov[W a f, W b g; μ] = if a = b then ∫ u in Ioi (0 : ℝ), f u * g u else 0 := by
  have := isProbabilityMeasure_of_isWhiteNoise hW
  rw [covariance_eq_sub (memLp_W hW a f hf) (memLp_W hW b g hg), integral_W hW a f hf, zero_mul,
    sub_zero]
  exact integral_W_mul hW a b f g hf hg

/-- If the kernels of a linear combination of values of one noise cancel pointwise, the linear
combination vanishes almost surely (its second moment is `∫ (∑ d_i f_i)² = 0`). -/
theorem sum_ae_eq_zero (hW : IsWhiteNoise μ K W) (a : Fin K) {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (fs : ι → ℝ → ℝ) (hfs : ∀ i : ι, MemLp (fs i) 2 (volume.restrict (Ioi (0 : ℝ))))
    (h0 : ∀ u : ℝ, ∑ i : ι, d i * fs i u = 0) :
    (fun x : Ω => ∑ i : ι, d i * W a (fs i) x) =ᵐ[μ] 0 := by
  have hE := integral_sq_sum μ d (fun i : ι => W a (fs i))
    (fun i : ι => memLp_W hW a (fs i) (hfs i))
  have hD := integral_sq_sum (volume.restrict (Ioi (0 : ℝ))) d fs hfs
  have hE' : ∫ x : Ω, (∑ i : ι, d i * W a (fs i) x) ^ 2 ∂μ = 0 := by
    rw [hE]
    have : ∑ i : ι, ∑ k : ι, d i * d k * ∫ x : Ω, W a (fs i) x * W a (fs k) x ∂μ =
        ∑ i : ι, ∑ k : ι, d i * d k * ∫ u in Ioi (0 : ℝ), fs i u * fs k u :=
      Finset.sum_congr rfl fun (i : ι) _ => Finset.sum_congr rfl fun (k : ι) _ => by
        rw [integral_W_mul hW a a _ _ (hfs i) (hfs k)]
        simp
    rw [this, ← hD]
    simp [h0]
  have hmem : MemLp (fun x : Ω => ∑ i : ι, d i * W a (fs i) x) 2 μ :=
    memLp_finsetSum _ fun (i : ι) _ => (memLp_W hW a (fs i) (hfs i)).const_mul (d i)
  rw [integral_eq_zero_iff_of_nonneg (fun x : Ω => sq_nonneg _) hmem.integrable_sq] at hE'
  filter_upwards [hE'] with x hx
  simpa using hx

/-- Almost sure linearity. -/
theorem ae_linear (hW : IsWhiteNoise μ K W) (a : Fin K) (f g : ℝ → ℝ) (c : ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    W a (fun u : ℝ => f u + c * g u) =ᵐ[μ] fun x : Ω => W a f x + c * W a g x := by
  have hh : MemLp (fun u : ℝ => f u + c * g u) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hf.add (hg.const_mul c)
  have h := sum_ae_eq_zero hW a ![1, -1, -c] ![fun u : ℝ => f u + c * g u, f, g]
    (by intro (i : Fin 3); fin_cases i <;> simpa)
    (by intro (u : ℝ); simp [Fin.sum_univ_three])
  filter_upwards [h] with x hx
  simp [Fin.sum_univ_three] at hx
  linarith

/-- Almost sure homogeneity. -/
theorem ae_smul (hW : IsWhiteNoise μ K W) (a : Fin K) (f : ℝ → ℝ) (c : ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    W a (fun u : ℝ => c * f u) =ᵐ[μ] fun x : Ω => c * W a f x := by
  have h := sum_ae_eq_zero hW a ![1, -c] ![fun u : ℝ => c * f u, f]
    (by intro (i : Fin 2); fin_cases i <;> simp [hf, hf.const_mul c])
    (by intro (u : ℝ); simp [Fin.sum_univ_two])
  filter_upwards [h] with x hx
  simp [Fin.sum_univ_two] at hx
  linarith

/-- `gauss` for an arbitrary finite index type. -/
theorem hasLaw_sum (hW : IsWhiteNoise μ K W) {ι : Type*} [Fintype ι] (as : ι → Fin K)
    (fs : ι → ℝ → ℝ) (hfs : ∀ i : ι, MemLp (fs i) 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasLaw (fun x : Ω => ∑ i : ι, W (as i) (fs i) x)
      (gaussianReal 0 (Real.toNNReal (∑ i : ι, ∑ k : ι,
        if as i = as k then ∫ u in Ioi (0 : ℝ), fs i u * fs k u else 0))) μ := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := hW.gauss (Fintype.card ι) (as ∘ e) (fs ∘ e) (fun i : Fin (Fintype.card ι) => hfs (e i))
  simp only [Function.comp_apply] at h
  convert h using 3
  · exact (Equiv.sum_comp e _).symm
  · rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun (i : Fin (Fintype.card ι)) _ => (Equiv.sum_comp e _).symm

/-- The white noise is a Gaussian process indexed by (noise, square-integrable kernel). -/
theorem isGaussianProcess_W (hW : IsWhiteNoise μ K W) :
    IsGaussianProcess
      (fun (p : Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))}) => W p.1 p.2.1)
      μ := by
  classical
  have := isProbabilityMeasure_of_isWhiteNoise hW
  refine ⟨fun I : Finset (Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))}) =>
    ?_⟩
  have hmeas : Measurable (fun ω : Ω => I.restrict
      (fun (p : Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))}) =>
        W p.1 p.2.1 ω)) :=
    Measurable.of_eval fun i : I => hW.meas _ _
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L : (I → ℝ) →L[ℝ] ℝ => ?_
  rw [Measure.map_map L.continuous.measurable hmeas]
  set c : I → ℝ := fun i : I => L (fun j : I => if i = j then 1 else 0) with hc
  have hae : (L ∘ fun ω : Ω => I.restrict
      (fun (p : Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))}) =>
        W p.1 p.2.1 ω))
      =ᵐ[μ] fun ω : Ω => ∑ i : I, W i.1.1 (fun u : ℝ => c i * i.1.2.1 u) ω := by
    have h := Filter.eventually_all.2 (fun i : I => ae_smul hW i.1.1 i.1.2.1 (c i) i.1.2.2)
    filter_upwards [h] with ω hω
    simp only [Function.comp_apply]
    rw [← L.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun (i : I) _ => ?_
    rw [hω i, smul_eq_mul, mul_comm]
    rfl
  rw [Measure.map_congr hae]
  exact ⟨0, _, (hasLaw_sum hW (fun i : I => i.1.1) (fun i : I => fun u : ℝ => c i * i.1.2.1 u)
    (fun i : I => i.1.2.2.const_mul (c i))).map_eq⟩

end Consequences

end WhiteNoise

/-- **Round 3a, target 1.** A white noise is a Gaussian process indexed by (noise,
square-integrable function), almost surely linear, with covariances `δ_{ab} ∫ f g`. -/
theorem whiteNoiseGaussianProcess : WhiteNoiseGaussianProcess := by
  intro (Ω : Type) _ (μ : Measure Ω) (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ) hW
  exact ⟨WhiteNoise.isGaussianProcess_W hW,
    fun (a : Fin K) (f g : ℝ → ℝ) (c : ℝ) hf hg => WhiteNoise.ae_linear hW a f g c hf hg,
    fun (a b : Fin K) (f g : ℝ → ℝ) hf hg => WhiteNoise.covariance_W hW a b f g hf hg⟩

namespace WhiteNoise

/-! ### Centered Gaussian elements of `L²` -/

theorem real_inner_Lp {α : Type*} [MeasurableSpace α] {ρ : Measure α} (Y Z : Lp ℝ 2 ρ) :
    inner ℝ Y Z = ∫ x : α, Y x * Z x ∂ρ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x : α => ?_)
  simp [mul_comm]

theorem norm_sq_Lp {α : Type*} [MeasurableSpace α] {ρ : Measure α} (Y : Lp ℝ 2 ρ) :
    ‖Y‖ ^ 2 = ∫ x : α, Y x ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, real_inner_Lp]
  simp_rw [sq]

theorem norm_sq_eq_of_hasLaw {α : Type*} [MeasurableSpace α] {ρ : Measure α} (Y : Lp ℝ 2 ρ)
    {v : ℝ≥0} (hY : HasLaw (⇑Y) (gaussianReal 0 v) ρ) : ‖Y‖ ^ 2 = v := by
  rw [norm_sq_Lp]
  exact (moments_of_hasLaw hY).2.2

theorem charFun_gaussianReal_sq (r t : ℝ) :
    charFun (gaussianReal 0 (r ^ 2).toNNReal) t =
      Complex.exp (-(((r ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg r)]
  congr 1
  simp

/-- The centered Gaussian elements of `L²(ρ)` form a closed set: limits in `L²` of centered
Gaussians are centered Gaussians (convergence in `L²` implies convergence in distribution, hence
of the characteristic functions; the variances are the squared norms). -/
theorem isClosed_gaussSet {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] :
    IsClosed {Y : Lp ℝ 2 ρ | ∃ v : ℝ≥0, HasLaw (⇑Y) (gaussianReal 0 v) ρ} := by
  refine IsSeqClosed.isClosed fun (Y : ℕ → Lp ℝ 2 ρ) (Y0 : Lp ℝ 2 ρ) hY hlim => ?_
  choose v hv using hY
  have hnorm : ∀ n : ℕ, (v n : ℝ) = ‖Y n‖ ^ 2 :=
    fun n : ℕ => (norm_sq_eq_of_hasLaw _ (hv n)).symm
  refine ⟨(‖Y0‖ ^ 2).toNNReal, (Lp.stronglyMeasurable Y0).measurable.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  have hcf : Tendsto (fun n : ℕ => charFun (ρ.map (Y n)) t) atTop
      (𝓝 (charFun (ρ.map Y0) t)) := by
    have hm := tendstoInMeasure_of_tendsto_Lp hlim
    have hd := hm.tendstoInDistribution
      (fun n : ℕ => (Lp.stronglyMeasurable (Y n)).measurable.aemeasurable)
    exact hd.tendsto_charFun t
  have hmap : ∀ n : ℕ, ρ.map (Y n) = gaussianReal 0 (v n) := fun n : ℕ => (hv n).map_eq
  have hv' : ∀ n : ℕ, v n = (‖Y n‖ ^ 2).toNNReal := fun n : ℕ => by
    rw [← hnorm n, Real.toNNReal_coe]
  have h1 : Tendsto (fun n : ℕ => ‖Y n‖) atTop (𝓝 ‖Y0‖) := (continuous_norm.tendsto _).comp hlim
  have h2 : Continuous (fun r : ℝ => Complex.exp (-(((r ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) :=
    Complex.continuous_exp.comp ((((Complex.continuous_ofReal.comp (continuous_pow 2)).mul
      continuous_const).div_const 2).neg)
  have hcf' : Tendsto (fun n : ℕ => charFun (ρ.map (Y n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (‖Y0‖ ^ 2).toNNReal) t)) := by
    rw [charFun_gaussianReal_sq]
    exact ((h2.tendsto _).comp h1).congr fun n : ℕ => by
      rw [Function.comp_apply, hmap n, hv' n, charFun_gaussianReal_sq]
  exact tendsto_nhds_unique hcf hcf'

/-! ### Independent standard Gaussians -/

/-- The product of standard Gaussians on `J → ℝ`. -/
def gaussProd (J : Type) : Measure (J → ℝ) :=
  Measure.infinitePi (fun _ : J => gaussianReal 0 1)

instance (J : Type) : IsProbabilityMeasure (gaussProd J) := by
  unfold gaussProd; infer_instance

section Gaussians

variable {J : Type}

theorem hasLaw_eval (j : J) :
    HasLaw (fun ω : J → ℝ => ω j) (gaussianReal 0 1) (gaussProd J) :=
  (measurePreserving_eval_infinitePi (fun _ : J => gaussianReal 0 1) j).hasLaw

theorem iIndep_eval : iIndepFun (fun (j : J) (ω : J → ℝ) => ω j) (gaussProd J) :=
  iIndepFun_infinitePi (P := fun _ : J => gaussianReal 0 1) (X := fun _ : J => id)
    (fun _ : J => measurable_id)

theorem memLp_eval (j : J) : MemLp (fun ω : J → ℝ => ω j) 2 (gaussProd J) :=
  (moments_of_hasLaw (hasLaw_eval j)).1

/-- The coordinates as elements of `L²(gaussProd J)`. -/
def coordL2 (j : J) : Lp ℝ 2 (gaussProd J) := (memLp_eval j).toLp _

theorem orthonormal_coordL2 : Orthonormal ℝ (coordL2 : J → Lp ℝ 2 (gaussProd J)) := by
  classical
  rw [orthonormal_iff_ite]
  intro (i : J) (j : J)
  rw [real_inner_Lp]
  have hi := (memLp_eval i).coeFn_toLp
  have hj := (memLp_eval j).coeFn_toLp
  have hcongr : ∫ x : J → ℝ, coordL2 i x * coordL2 j x ∂(gaussProd J) =
      ∫ x : J → ℝ, x i * x j ∂(gaussProd J) := by
    refine integral_congr_ae ?_
    filter_upwards [hi, hj] with x hxi hxj
    simp only [coordL2] at *
    rw [hxi, hxj]
  rw [hcongr]
  split_ifs with h
  · subst h
    simp_rw [← sq]
    rw [(moments_of_hasLaw (hasLaw_eval i)).2.2]
    simp
  · rw [(iIndep_eval.indepFun h).integral_fun_mul_eq_mul_integral
      (hasLaw_eval i).aemeasurable.aestronglyMeasurable
      (hasLaw_eval j).aemeasurable.aestronglyMeasurable,
      (moments_of_hasLaw (hasLaw_eval i)).2.1, zero_mul]

/-- Finite linear combinations of the coordinates are centered Gaussians. -/
theorem span_subset_gaussSet :
    (Submodule.span ℝ (Set.range (coordL2 : J → Lp ℝ 2 (gaussProd J))) :
        Set (Lp ℝ 2 (gaussProd J))) ⊆
      {Y : Lp ℝ 2 (gaussProd J) | ∃ v : ℝ≥0, HasLaw (⇑Y) (gaussianReal 0 v) (gaussProd J)} := by
  intro (Y : Lp ℝ 2 (gaussProd J)) hY
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hY
  set s : Finset J := c.support
  have hae : ⇑(c.sum fun (i : J) (r : ℝ) => r • coordL2 i) =ᵐ[gaussProd J]
      fun ω : J → ℝ => ∑ i ∈ s, c i * ω i := by
    have h1 := Lp.coeFn_fun_finsetSum s (fun i : J => c i • coordL2 i)
    have h2 : ∀ i ∈ s, ⇑(c i • coordL2 i) =ᵐ[gaussProd J] fun ω : J → ℝ => c i * ω i :=
      fun (i : J) _ => (Lp.coeFn_smul _ _).trans ((memLp_eval i).coeFn_toLp.mono
        fun (ω : J → ℝ) hω => by
          simp only [Pi.smul_apply, smul_eq_mul, coordL2] at hω ⊢
          rw [hω])
    have h2' := (Filter.eventually_all_finset s).2 h2
    filter_upwards [h1, h2'] with ω hω1 hω2
    rw [Finsupp.sum, hω1]
    exact Finset.sum_congr rfl fun (i : J) hi => hω2 i hi
  have hG : HasGaussianLaw (fun ω : J → ℝ => ∑ i ∈ s, c i * ω i) (gaussProd J) := by
    have h := iIndepFun.hasGaussianLaw_fun_sum (X := fun (i : s) (ω : J → ℝ) => c i * ω i)
      (fun i : s => ((hasLaw_eval i.1).hasGaussianLaw).fun_smul (c i))
      ((iIndep_eval.precomp Subtype.val_injective).comp (fun (i : s) (x : ℝ) => c i * x)
        (fun i : s => measurable_const_mul _))
    simpa only [Finset.sum_coe_sort s (fun i : J => c i * _)] using h
  have hmean : ∫ ω : J → ℝ, (∑ i ∈ s, c i * ω i) ∂(gaussProd J) = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun (i : J) _ => ?_
      rw [integral_const_mul, (moments_of_hasLaw (hasLaw_eval i)).2.1, mul_zero]
    · exact fun (i : J) _ => ((memLp_eval i).integrable one_le_two).const_mul _
  have hlaw : HasLaw (fun ω : J → ℝ => ∑ i ∈ s, c i * ω i)
      (gaussianReal 0 (Var[fun ω : J → ℝ => ∑ i ∈ s, c i * ω i; gaussProd J]).toNNReal)
      (gaussProd J) :=
    ⟨hG.aemeasurable, by rw [hG.map_eq_gaussianReal, hmean]⟩
  exact ⟨_, hlaw.congr hae⟩

end Gaussians

/-! ### The construction -/

section Construction

variable {w : Type} (b : HilbertBasis w ℝ (Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))))) (K : ℕ)

theorem orthonormal_slice (a : Fin K) :
    Orthonormal ℝ (fun j : w => coordL2 (J := Fin K × w) (a, j)) :=
  orthonormal_coordL2.comp (fun j : w => (a, j)) (Prod.mk_right_injective a)

/-- `T_a x = ∑_j ⟨x, e_j⟩ ξ_{a,j}`: a linear isometry from `L²((0,∞))` into
`L²(gaussProd (Fin K × w))`. -/
def wienerIso (a : Fin K) :
    Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 (gaussProd (Fin K × w)) :=
  (orthonormal_slice K a).orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

theorem hasSum_wienerIso (a : Fin K) (x : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasSum (fun j : w => (b.repr x j) • coordL2 (J := Fin K × w) (a, j)) (wienerIso b K a x) := by
  have h := (orthonormal_slice K a).orthogonalFamily.hasSum_linearIsometry (b.repr x)
  simp only [LinearIsometry.toSpanSingleton_apply] at h
  exact h

theorem wienerIso_mem_closure (a : Fin K) (x : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    wienerIso b K a x ∈ closure (Submodule.span ℝ (Set.range (coordL2 (J := Fin K × w))) :
      Set (Lp ℝ 2 (gaussProd (Fin K × w)))) :=
  mem_closure_of_tendsto (hasSum_wienerIso b K a x) (Eventually.of_forall fun _ : Finset w =>
    Submodule.sum_mem _ fun (j : w) _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, j), rfl⟩))

/-- `⟨T_a x, T_{a'} y⟩ = δ_{a a'} ⟨x, y⟩`. -/
theorem inner_wienerIso (a a' : Fin K) (x y : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    inner ℝ (wienerIso b K a x) (wienerIso b K a' y) = if a = a' then inner ℝ x y else 0 := by
  split_ifs with h
  · subst h
    exact (wienerIso b K a).inner_map_map x y
  · have h1 : ∀ j : w, inner ℝ (coordL2 (J := Fin K × w) (a, j)) (wienerIso b K a' y) = 0 := by
      intro (j : w)
      have hs := (hasSum_wienerIso b K a' y).mapL (innerSL ℝ (coordL2 (J := Fin K × w) (a, j)))
      have h0 : (fun k : w => (innerSL ℝ (coordL2 (J := Fin K × w) (a, j)))
          ((b.repr y k) • coordL2 (J := Fin K × w) (a', k))) = fun _ : w => 0 := by
        funext k
        rw [innerSL_apply_apply, inner_smul_right,
          orthonormal_coordL2.2 (fun hk : (a, j) = (a', k) => h (congrArg Prod.fst hk)),
          mul_zero]
      rw [h0] at hs
      rw [← innerSL_apply_apply]
      exact hs.unique hasSum_zero
    have hs := (hasSum_wienerIso b K a x).mapL (innerSL ℝ (wienerIso b K a' y))
    have h0 : (fun j : w => (innerSL ℝ (wienerIso b K a' y))
        ((b.repr x j) • coordL2 (J := Fin K × w) (a, j))) = fun _ : w => 0 := by
      funext j
      rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, h1 j, mul_zero]
    rw [h0] at hs
    rw [real_inner_comm, ← innerSL_apply_apply]
    exact hs.unique hasSum_zero

open Classical in
/-- The white noise: `W a f = T_a f` for `f` square integrable on `(0,∞)`, and `0` otherwise. -/
def noise (a : Fin K) (f : ℝ → ℝ) : (Fin K × w → ℝ) → ℝ :=
  if hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) then ⇑(wienerIso b K a (hf.toLp f)) else 0

theorem noise_of_memLp (a : Fin K) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    noise b K a f = ⇑(wienerIso b K a (hf.toLp f)) := by
  unfold noise
  rw [dite_eq_left hf]

theorem isWhiteNoise_noise : IsWhiteNoise (gaussProd (Fin K × w)) K (noise b K) where
  meas a f := by
    by_cases hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))
    · rw [noise_of_memLp b K a f hf]
      exact (Lp.stronglyMeasurable _).measurable
    · unfold noise
      rw [dite_eq_right hf]
      exact measurable_const
  gauss n as fs hfs := by
    obtain ⟨Y, hY⟩ : ∃ Y : Lp ℝ 2 (gaussProd (Fin K × w)),
        Y = ∑ i : Fin n, wienerIso b K (as i) ((hfs i).toLp (fs i)) := ⟨_, rfl⟩
    have hYmem :
        Y ∈ (Submodule.span ℝ (Set.range (coordL2 (J := Fin K × w)))).topologicalClosure := by
      rw [hY]
      refine Submodule.sum_mem _ fun (i : Fin n) _ => ?_
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact wienerIso_mem_closure b K (as i) _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hYmem
    obtain ⟨v, hv⟩ := closure_minimal span_subset_gaussSet (isClosed_gaussSet _) hYmem
    have hvY : (v : ℝ) = ‖Y‖ ^ 2 := (norm_sq_eq_of_hasLaw Y hv).symm
    have hnorm : ‖Y‖ ^ 2 = ∑ i : Fin n, ∑ k : Fin n,
        if as i = as k then ∫ u in Ioi (0 : ℝ), fs i u * fs k u else 0 := by
      rw [← real_inner_self_eq_norm_sq, hY, sum_inner]
      refine Finset.sum_congr rfl fun (i : Fin n) _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun (k : Fin n) _ => ?_
      rw [inner_wienerIso]
      split_ifs
      · rw [real_inner_Lp]
        refine integral_congr_ae ?_
        filter_upwards [(hfs i).coeFn_toLp, (hfs k).coeFn_toLp] with u hi hk
        rw [hi, hk]
      · rfl
    have hv' : v = (∑ i : Fin n, ∑ k : Fin n,
        if as i = as k then ∫ u in Ioi (0 : ℝ), fs i u * fs k u else 0).toNNReal := by
      rw [← hnorm, ← hvY, Real.toNNReal_coe]
    rw [← hv']
    refine hv.congr ?_
    have h1 := Lp.coeFn_fun_finsetSum Finset.univ
      (fun i : Fin n => wienerIso b K (as i) ((hfs i).toLp (fs i)))
    filter_upwards [h1] with ω hω
    rw [hY, hω]
    refine Finset.sum_congr rfl fun (i : Fin n) _ => ?_
    rw [noise_of_memLp b K (as i) (fs i) (hfs i)]

end Construction

end WhiteNoise

/-- **Round 3a, target 2.** For every `K` there are a probability space and `K` independent
white noises on it. -/
theorem whiteNoiseExists : WhiteNoiseExists := by
  intro (K : ℕ)
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))))
  exact ⟨Fin K × w → ℝ, inferInstance, WhiteNoise.gaussProd (Fin K × w), inferInstance,
    WhiteNoise.noise b K, WhiteNoise.isWhiteNoise_noise b K⟩

namespace WhiteNoise

/-- The σ-algebra generated by a family of white-noise values, as a supremum over a subtype. -/
theorem iSup_comap_eq {Ω : Type} {K : ℕ} (W : Fin K → (ℝ → ℝ) → Ω → ℝ)
    (S : Set (Fin K × (ℝ → ℝ))) :
    (⨆ p ∈ S, MeasurableSpace.comap (W p.1 p.2) (inferInstance : MeasurableSpace ℝ)) =
      MeasurableSpace.comap (fun (ω : Ω) (s : S) => W s.1.1 s.1.2 ω) MeasurableSpace.pi := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_subtype']
  congr 1
  funext s
  rw [MeasurableSpace.comap_comp]
  rfl

end WhiteNoise

/-- **Round 3a, target 3.** Families of white-noise values with orthogonal kernels (on the same
noise) generate independent σ-algebras. -/
theorem whiteNoiseIndep : WhiteNoiseIndep := by
  intro (Ω : Type) _ (μ : Measure Ω) (K : ℕ) (W : Fin K → (ℝ → ℝ) → Ω → ℝ) hW
    (S : Set (Fin K × (ℝ → ℝ))) (T : Set (Fin K × (ℝ → ℝ))) hS hT horth
  obtain ⟨hGP, -, hcov⟩ := whiteNoiseGaussianProcess Ω μ K W hW
  have hP := WhiteNoise.isProbabilityMeasure_of_isWhiteNoise hW
  let φ : S ⊕ T → Fin K × {f : ℝ → ℝ // MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))} :=
    Sum.elim (fun s : S => (s.1.1, ⟨s.1.2, hS s.1 s.2⟩))
      (fun t : T => (t.1.1, ⟨t.1.2, hT t.1 t.2⟩))
  have h1 := hGP.comp_right φ
  have h2 : IsGaussianProcess
      (Sum.elim (fun (s : S) => W s.1.1 s.1.2) (fun (t : T) => W t.1.1 t.1.2)) μ := by
    convert h1 using 1
    funext i
    cases i <;> rfl
  have h3 := h2.indepFun_of_covariance_eq_zero (fun s : S => (hW.meas _ _).aemeasurable)
    (fun t : T => (hW.meas _ _).aemeasurable) (fun (s : S) (t : T) => by
      rw [hcov s.1.1 t.1.1 s.1.2 t.1.2 (hS s.1 s.2) (hT t.1 t.2)]
      split_ifs with h
      · exact horth s.1 s.2 t.1 t.2 h
      · rfl)
  rw [IndepFun_iff_Indep] at h3
  rw [WhiteNoise.iSup_comap_eq W S, WhiteNoise.iSup_comap_eq W T]
  exact h3

end

end LocalSigns
