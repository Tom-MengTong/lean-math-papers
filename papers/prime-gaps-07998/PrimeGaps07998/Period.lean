import PrimeGaps07998.Tent

/-!
# Folding an absolute integral onto one period

A nonnegative integral is used before integrability is known. This
also proves that the Bochner integral defining the norm is genuine.
-/
noncomputable section
namespace PrimeGaps.Fourier
open Set MeasureTheory
open scoped ENNReal FourierTransform

theorem ft_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (ft f) := by
  have h : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  simp_rw [show ft f = fun t => 𝓕 f (-t) from funext (ft_eq f)]
  exact h.comp continuous_neg

theorem fold_positive {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, 0 ≤ g t)
    (hs : ∀ t, HasSum (fun i : ℤ => f (t+i)) (g t)) :
    Integrable f ∧ (∫ t, f t) = ∫ t in (0:ℝ)..1, g t := by
  let F := fun x => ENNReal.ofReal (f x)
  have hF : Measurable F := hf.measurable.ennreal_ofReal
  have hl : (∫⁻ x, F x) = ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (g x) := by
    have hterm : ∀ i : ℤ, (∫⁻ x in Ioc (i:ℝ) (i+1), F x) =
        ∫⁻ x in Ioc (0:ℝ) 1, F (x+i) := by
      intro i
      have he := setLIntegral_map (μ := volume) (s := Ioc (i:ℝ) (i+1))
        measurableSet_Ioc hF (measurable_id'.add_const (i:ℝ))
      rw [map_add_right_eq_self] at he
      have hc : (fun x : ℝ => x + i) ⁻¹' Ioc (i : ℝ) (i+1) = Ioc 0 1 := by
        ext x
        simp only [mem_preimage,mem_Ioc]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      rwa [hc] at he
    have hpart := lintegral_iUnion (μ := volume) (fun i => measurableSet_Ioc)
      (pairwise_disjoint_Ioc_intCast (α := ℝ)) F
    rw [iUnion_Ioc_intCast,Measure.restrict_univ] at hpart
    rw [hpart]
    simp_rw [hterm]
    have hm : ∀ i : ℤ, AEMeasurable (fun t => F (t+i)) (volume.restrict (Ioc 0 1)) :=
      fun i => (hF.comp (measurable_id'.add_const (i:ℝ))).aemeasurable
    rw [← lintegral_tsum hm]
    apply lintegral_congr
    intro t
    rw [← (hs t).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h0 _) (hs t).summable]
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Ioc
    (Filter.Eventually.of_forall h1)] at hl
  have h0' : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall h0
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable h0').mp
    exact hl ▸ ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0' hf.aestronglyMeasurable,
      intervalIntegral.integral_of_le zero_le_one]
    exact (congrArg ENNReal.toReal hl).trans
      (ENNReal.toReal_ofReal (integral_nonneg h1))

theorem fold_box {p : ℝ → ℝ} (hc : Continuous p) (hp : Function.Periodic p 1) :
    Integrable (fun t => ‖ft box t‖^2 * |p t|) ∧
    (∫ t, ‖ft box t‖^2 * |p t|) = ∫ t in (0:ℝ)..1, |p t| := by
  refine fold_positive (((ft_cont box_integrable).norm.pow 2).mul hc.abs) hc.abs
    (fun t => by positivity) (fun t => abs_nonneg _) ?_
  intro t
  have he : ∀ i : ℤ, p (t+i) = p t := fun i => by simpa using hp.int_mul i t
  simp_rw [he]
  simpa only [one_mul] using (box_parseval t).mul_right |p t|

end PrimeGaps.Fourier
