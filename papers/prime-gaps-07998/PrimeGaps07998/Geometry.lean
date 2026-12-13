import PrimeGaps07998.FiveColumns
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-! Elementary geometric integrals in the main terms of CROSS. -/
noncomputable section
open intervalIntegral

namespace PrimeGaps
def wide (y : ℝ) : ℝ := 37 / 36 * y
def slab (f : ℝ → ℝ) : ℝ :=
  ∫ y in (3 / 100 : ℝ)..(17 / 100 : ℝ), ∫ u in y..wide y, f u

theorem wide_le_b {y : ℝ} (hy : y ≤ 17 / 100) : wide y ≤ b := by
  unfold wide b c β
  linarith

theorem triangle_area : (∫ u in (0 : ℝ)..b, u) = v := by
  rw [integral_id]; unfold v; ring

theorem strip_width : (∫ y in (3 / 100 : ℝ)..(17 / 100 : ℝ), (wide y - y)) = dE := by
  have eq : (fun y => wide y - y) = (fun y : ℝ => y / 36) := by
    funext y; unfold wide; ring
  rw [eq, integral_div, integral_id]
  norm_num [dE]

theorem slab_const (r : ℝ) : slab (fun _ => r) = r * dE := by
  simp only [slab, integral_const, smul_eq_mul]
  rw [integral_mul_const, strip_width, mul_comm]

private theorem cont_inner {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun y => ∫ u in y..wide y, f u := by
  have hc := continuous_primitive (μ := MeasureTheory.volume) (f := f)
    (fun x y => hf.intervalIntegrable x y) 0
  have h := (hc.comp (show Continuous wide by unfold wide; fun_prop)).sub hc
  convert h using 1
  funext y
  change _ = (∫ u in (0 : ℝ)..wide y, f u) - ∫ u in (0 : ℝ)..y, f u
  exact eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))

theorem slab_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    slab (fun u => f u + g u) = slab f + slab g := by
  unfold slab
  rw [← integral_add ((cont_inner hf).intervalIntegrable _ _)
    ((cont_inner hg).intervalIntegrable _ _)]
  exact integral_congr fun _ _ => integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem slab_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    slab (fun u => f u - g u) = slab f - slab g := by
  unfold slab
  rw [← integral_sub ((cont_inner hf).intervalIntegrable _ _)
    ((cont_inner hg).intervalIntegrable _ _)]
  exact integral_congr fun _ _ => integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem AE_integral : slab (fun u => 1 - β + u) = (1 - β) * dE + slab (fun u => u) := by
  rw [slab_add (f := fun _ => 1 - β) (g := fun u => u) continuous_const continuous_id, slab_const]

theorem VE_integral : -slab (fun u => b - u) = -b * dE + slab (fun u => u) := by
  rw [slab_sub (f := fun _ => b) (g := fun u => u) continuous_const continuous_id, slab_const]
  ring

theorem EE_integral :
    dE + 2 * slab (fun u => max (17 / 100 - u) 0) ≤ 128 / 100 * dE := by
  have hf : Continuous (fun u : ℝ => max (17 / 100 - u) 0) := by fun_prop
  have hg : Continuous (fun _ : ℝ => (14 / 100 : ℝ)) := continuous_const
  have h : slab (fun u => max (17 / 100 - u) 0) ≤ slab (fun _ => 14 / 100) := by
    refine integral_mono_on (by norm_num) ((cont_inner hf).intervalIntegrable _ _)
      ((cont_inner hg).intervalIntegrable _ _) ?_
    intro y hy
    have lo := hy.1
    have hw : y ≤ wide y := by unfold wide; linarith
    refine integral_mono_on hw (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) ?_
    intro u hu
    exact max_le (by linarith [hu.1]) (by norm_num)
  rw [slab_const] at h
  linarith

theorem AV_integral :
    (∫ y in (0 : ℝ)..b, ∫ u in (0 : ℝ)..y, (1 - β + 2 * u - y)) = (1 - β) * v := by
  rw [← triangle_area, ← integral_const_mul]
  refine integral_congr fun y _ => ?_
  rw [integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _),
    integral_add (continuous_const.intervalIntegrable _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul, integral_id, integral_const, integral_const]
  simp only [smul_eq_mul]
  ring

theorem AA_integral :
    (∫ u in (0 : ℝ)..b, ((1 - β + u) * (β - u + 2 * b - 2 * u))) =
      (1 - β) * β * b + v := by
  let k : ℝ := β + 2 * b - 3 * (1 - β)
  have he : (fun u : ℝ => (1 - β + u) * (β - u + 2 * b - 2 * u)) =
      (fun u => (1 - β) * (β + 2 * b) + k * u - 3 * u ^ 2) := by
    funext u; dsimp only [k]; ring
  rw [he, integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (continuous_const.intervalIntegrable _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const, integral_const_mul, integral_id, integral_const_mul, integral_pow]
  simp only [smul_eq_mul, Nat.cast_ofNat, k, v]
  ring

end PrimeGaps
