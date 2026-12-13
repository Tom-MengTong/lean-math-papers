import PrimeGaps07998.RemoveIntegral
import PrimeGaps07998.ShiftResponse

/-! Partial summation with a sharp floor, at the actual product d*e.
At the lower endpoint the integrand is a constant times the derivative,
so its integral is exactly zero. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open MeasureTheory Wings PositiveSide

theorem integrate_primitive {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hl : 0 < logM x)
    (ht : 0 < bandwidth a x) {r : ℕ} (hr : 0 < r) :
    IntegrableOn (fun u => slope w (bandwidth a x) u * primitive (start a x u) r) strip ∧
    (∫ u in strip, slope w (bandwidth a x) u * primitive (start a x u) r) =
      -Real.sqrt x * combined w a x r := by
  have hm : IntegrableOn (fun u => slope w (bandwidth a x) u * start a x u) strip :=
    ((slope_cont hw _).mul (start_cont a x)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp := count_int hw hx ht hr
  have he (u : ℝ) : slope w (bandwidth a x) u * primitive (start a x u) r =
      (slope w (bandwidth a x) u * start a x u)/r - slope w (bandwidth a x) u * countAt a x r u := by
    rw [primitive,mul_sub,← mul_div_assoc]
    rfl
  simp only [he]
  refine ⟨(hm.div_const (r:ℝ)).sub hp,?_⟩
  rw [integral_sub (hm.div_const (r:ℝ)) hp,integral_div,main_integral hw ha hx hl,
    count_integral hw hx ht hr,combined]
  have h := Real.sqrt_pos.mpr hx
  field_simp
  ring

def sharpWeight (a x u : ℝ) := interval (start a x (-6)) (start a x u)

theorem integrate_sharp {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hl : 0 < logM x)
    (ht : 0 < bandwidth a x) {r : ℕ} (hr : 0 < r) :
    IntegrableOn (fun u => slope w (bandwidth a x) u * sharpWeight a x u r) strip ∧
    (∫ u in strip, slope w (bandwidth a x) u * sharpWeight a x u r) =
      -Real.sqrt x * combined w a x r := by
  obtain ⟨hi,he⟩ := integrate_primitive hw ha hx hl ht hr
  have hc := (slope_int hw (bandwidth a x)).mul_const (primitive (start a x (-6)) r)
  simp only [sharpWeight,interval,mul_sub]
  refine ⟨hi.sub hc,?_⟩
  rw [integral_sub hi hc,he,integral_mul_const,slope_total hw,zero_mul,sub_zero]

theorem summation {w : ℝ → ℝ} (hw : RegularTest w) {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hl : 0 < logM x)
    (ht : 0 < bandwidth a x) (N : ℕ) (f : Column) :
    IntegrableOn (fun u => slope w (bandwidth a x) u * remove N f (sharpWeight a x u)) strip ∧
    (∫ u in strip, slope w (bandwidth a x) u * remove N f (sharpWeight a x u)) =
      -Real.sqrt x * remove N f (combined w a x) := by
  simpa only [remove_scale] using remove_integral N f
    (fun u r => slope w (bandwidth a x) u * sharpWeight a x u r)
    (combined w a x) (-Real.sqrt x)
    (fun _ hr => (integrate_sharp hw ha hx hl ht hr).1)
    (fun _ hr => (integrate_sharp hw ha hx hl ht hr).2)

end PrimeGaps.Sharp
