import PrimeGaps07998.Cosine

/-!
# A single period for the exact L¹ norm of the numerical witness

The unit box, the cardinal triangle, the original polygon and its
rescaling are related pointwise, before taking norms.
-/
noncomputable section
namespace PrimeGaps.Fourier
open MeasureTheory Complex
open scoped Real

theorem ft_polygon (l : List ℤ) (t : ℝ) :
    ft (freq (polygon l)) t =
      (↑((unit:ℝ)⁻¹ * (mesh:ℝ)⁻¹) : ℂ) *
        (↑(‖ft box (t / mesh)‖^2 * poly l (t / mesh) : ℝ) : ℂ) := by
  have hm : 0 < (mesh : ℝ) := by norm_num [mesh]
  have hh : freq (fun x => spline l (↑mesh * |x|)) = dilate (freq (evenSpline l)) mesh := by
    funext x
    simp only [freq,dilate,evenSpline,abs_mul,abs_of_pos hm]
  unfold polygon
  rw [ft_scale,hh]
  unfold ft
  rw [transform_dilate _ hm,show 2*π*t/mesh = 2*π*(t/mesh) by ring]
  rw [show transform (freq (evenSpline l)) ↑(2*π*(t/(mesh:ℝ))) =
    _ from ft_evenSpline l (t/mesh),ft_tent]
  simp only [ft,ofReal_mul,mul_assoc]

theorem norm_ft_polygon (l : List ℤ) (t : ℝ) :
    ‖ft (freq (polygon l)) t‖ =
      ((unit:ℝ)⁻¹ * (mesh:ℝ)⁻¹) *
        (‖ft box (t/mesh)‖^2 * |poly l (t/mesh)|) := by
  rw [ft_polygon,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (unit:ℝ)⁻¹ * (mesh:ℝ)⁻¹ by positivity),abs_mul,
    abs_of_nonneg (sq_nonneg _)]

theorem integrable_polygon_transform (l : List ℤ) : Integrable (ft (freq (polygon l))) := by
  have hm : (mesh:ℝ) ≠ 0 := by norm_num [mesh]
  have hi : Integrable (freq (polygon l)) :=
    ((polygon_continuous l).integrable_of_hasCompactSupport (polygon_compact l)).ofReal
  rw [← integrable_norm_iff (ft_cont hi).aestronglyMeasurable]
  simp_rw [norm_ft_polygon]
  exact ((fold_box (poly_cont l) (poly_period l)).1.comp_div hm).const_mul _

theorem norm_polygon (l : List ℤ) :
    (data (polygon l)).norm = (∫ t in (0:ℝ)..1, |poly l t|) / unit := by
  change (∫ t : ℝ, ‖ft (freq (polygon l)) t‖) = _
  simp_rw [norm_ft_polygon]
  rw [integral_const_mul,
    Measure.integral_comp_div (fun t => ‖ft box t‖^2 * |poly l t|) mesh,
    (fold_box (poly_cont l) (poly_period l)).2,abs_of_nonneg (Nat.cast_nonneg _),
    smul_eq_mul]
  have hm : (mesh:ℝ) ≠ 0 := by norm_num [mesh]
  field_simp

theorem norm_witness :
    (data witness).norm = (∫ t in (0:ℝ)..1, |poly nodes t|) / unit := norm_polygon nodes

end PrimeGaps.Fourier
