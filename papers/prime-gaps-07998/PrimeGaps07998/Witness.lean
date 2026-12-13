import PrimeGaps07998.Spline

/-!
# The actual Fourier witness
We evaluate the even piecewise-linear function in data.
FourierProof supplies the L¹ norm bound used by this module.
-/
noncomputable section
open MeasureTheory Set
namespace PrimeGaps.Fourier

theorem truncate {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) (h : ∀ x, b ≤ x → g x = 0) :
    (∫ x in Ioi a, g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  ext x
  by_cases ha : a < x
  · rw [indicator_of_mem (show x ∈ Ioi a from ha)]
    by_cases hb : x ≤ b
    · rw [indicator_of_mem (show x ∈ Ioc a b from ⟨ha,hb⟩)]
    · rw [indicator_of_notMem (show x ∉ Ioc a b from fun hx => hb hx.2),h _ (le_of_not_ge hb)]
  · rw [indicator_of_notMem (show x ∉ Ioi a from ha),
      indicator_of_notMem (show x ∉ Ioc a b from fun hx => ha hx.1)]

theorem fold_tail (g : ℝ → ℝ) :
    (∫ x in {x : ℝ | 1 < |x|}, g |x|) = 2 * ∫ x in Ioi (1 : ℝ), g x := by
  let k := (Ioi (1 : ℝ)).indicator g
  have he : {x : ℝ | 1 < |x|}.indicator (fun x => g |x|) = (fun x => k |x|) := by
    ext x
    simp only [indicator,k,mem_ofPred_eq,mem_Ioi]
  rw [← integral_indicator (measurableSet_lt measurable_const (continuous_abs (G := ℝ)).measurable),
    he,integral_comp_abs]
  unfold k
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]

def polygon (l : List ℤ) (v : ℝ) : ℝ := (unit : ℝ)⁻¹ * spline l (↑mesh * |v|)
def witness := polygon nodes

@[fun_prop] theorem polygon_continuous (l : List ℤ) : Continuous (polygon l) := by
  unfold polygon
  fun_prop

theorem polygon_compact (l : List ℤ) : HasCompactSupport (polygon l) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(l.length : ℝ)) (b := ↑l.length)) ?_
  intro x hx
  have hl : (l.length : ℝ) ≤ |x| := le_of_not_ge fun h => hx (abs_le.mp h)
  unfold polygon
  rw [spline_end l (hl.trans (le_mul_of_one_le_left (abs_nonneg x) (by norm_num [mesh]))),
    mul_zero]

theorem integral_polygon (l : List ℤ) :
    (data (polygon l)).value = zeroSum l / (↑mesh * (unit : ℝ)) := by
  let r := (l.length : ℝ) / (mesh : ℝ)
  have hm : 0 < (mesh : ℝ) := by norm_num [mesh]
  have hr : 0 ≤ r := by unfold r; positivity
  have he : (↑mesh : ℝ) * r = l.length := mul_div_cancel₀ _ hm.ne'
  have hz : ∀ t, r ≤ t → (unit : ℝ)⁻¹ * spline l (↑mesh * t) = 0 := by
    intro t ht
    rw [spline_end l (he.ge.trans (mul_le_mul_of_nonneg_left ht hm.le)),mul_zero]
  change (∫ x : ℝ, (unit : ℝ)⁻¹ * spline l (↑mesh * |x|)) = _
  rw [integral_comp_abs (f := fun t => (unit : ℝ)⁻¹ * spline l (↑mesh*t)),truncate hr _ hz,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (spline l) hm.ne',
    he,mul_zero,smul_eq_mul,← spline_area l]
  ring

theorem tail_polygon {l : List ℤ} (hlen : mesh ≤ l.length) :
    (data (polygon l)).wing ≤ wingSum (l.drop mesh) /
      ((areaScale : ℝ) * mesh * unit) := by
  let r := (l.length : ℝ) / (mesh : ℝ)
  have hm : 0 < (mesh : ℝ) := by norm_num [mesh]
  have hu : 0 < (unit : ℝ) := by norm_num [unit]
  have hr : 1 ≤ r := (one_le_div hm).mpr (by exact_mod_cast hlen)
  have he : (↑mesh : ℝ) * r = l.length := mul_div_cancel₀ _ hm.ne'
  let g := fun t : ℝ => max (spline l t) 0
  have hfun : ∀ t, max ((unit : ℝ)⁻¹ * spline l (↑mesh * t)) 0 =
      (unit : ℝ)⁻¹ * g (↑mesh * t) := by
    intro t
    simp [g,mul_max_of_nonneg _ _ (inv_pos.mpr hu).le]
  have hz : ∀ t, r ≤ t → (unit : ℝ)⁻¹ * g (↑mesh * t) = 0 := by
    intro t ht
    simp [g,spline_end l (he.ge.trans (mul_le_mul_of_nonneg_left ht hm.le))]
  change (∫ x in {x : ℝ | 1 < |x|}, max ((unit : ℝ)⁻¹ * spline l (↑mesh * |x|)) 0) ≤ _
  simp_rw [hfun]
  rw [fold_tail (fun t => (unit : ℝ)⁻¹ * g (↑mesh * t)),truncate hr _ hz,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hm.ne',
    he,mul_one,smul_eq_mul, tail_spline hlen (fun x => max x 0)]
  apply (le_div_iff₀ (mul_pos (mul_pos scale_pos hm) hu)).mpr
  convert spline_wing (l.drop mesh) using 1
  field_simp

theorem witness_value : (data witness).value = 13000000000001 / 13000000000000 := by
  unfold witness
  rw [integral_polygon,zero_nodes]
  norm_num [mesh,unit]

theorem witness_wing : (data witness).wing ≤ 3093965655907692902 / 10^20 := by
  have h := tail_polygon (l := nodes) (by rw [size_nodes]; omega)
  apply h.trans
  rw [div_le_div_iff₀ (by norm_num [areaScale,mesh,unit]) (by norm_num)]
  convert (Nat.cast_le (α := ℝ)).mpr wing_nodes using 1 <;> push_cast <;> ring

/-- Use the unrounded integer sum here. Rounding the wing first need not
retain the last printed digit of the denominator. -/
theorem witness_denom :
    89874294217037060993 / (10 : ℝ)^20 < (data witness).denom := by
  have h := tail_polygon (l := nodes) (by rw [size_nodes]; omega)
  have hc := (Nat.cast_lt (α := ℝ)).mpr denom_nodes
  rw [TestData.denom,witness_value]
  unfold witness
  generalize wingSum (nodes.drop mesh) = q at h hc
  norm_num [areaScale,mesh,unit] at h hc
  linarith only [h,hc]

/-- The actual polygon, with no parameters left for the denominator. -/
theorem witness_bounds
    (hn : (data witness).norm ≤ (74959688984412402208 + 21753036725997) / 10^20) :
    WitnessBounds (data witness) :=
  ⟨witness_value, data_wing_nonneg _, witness_wing, data_norm_nonneg _, hn⟩

end PrimeGaps.Fourier
