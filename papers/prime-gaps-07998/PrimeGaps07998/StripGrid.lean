import PrimeGaps07998.StripMass
import PrimeGaps07998.GridSum

/-! Integrating a bounded test over the moving strip. No derivative
hypothesis is used at a corner of the test. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset intervalIntegral Pair

structure StripTest (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  bound : ∀ u ∈ Set.Icc 0 b, |F u| ≤ 1

def sliceE (F : ℝ → ℝ) (y : ℝ) := ∫ u in y..wide y, F u
def potE (F : ℝ → ℝ) (t : ℝ) := ∫ y in (3/100:ℝ)..t, sliceE F y

variable {F : ℝ → ℝ} {x y z : ℝ}

theorem StripTest.short (hf : StripTest F) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    |∫ u in x..y, F u| ≤ y-x := by
  have h := norm_integral_le_of_norm_le_const (a := x) (b := y) (f := F) (C := 1)
    (by
      intro u hu
      rw [Set.uIoc_of_le hxy] at hu
      exact (Real.norm_eq_abs _).le.trans (hf.bound u ⟨hx.trans hu.1.le,hu.2.trans hy⟩))
  rwa [Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr hxy)] at h

theorem StripTest.slice (hf : StripTest F) :
    Continuous (sliceE F) := by
  have h := continuous_primitive (μ := MeasureTheory.volume) (f := F)
    (fun a b => hf.cont.intervalIntegrable a b) 0
  convert (h.comp (show Continuous wide by unfold wide; fun_prop)).sub h using 1
  funext y
  change (∫ u in y..wide y, F u) = (∫ u in (0:ℝ)..wide y, F u) - ∫ u in (0:ℝ)..y, F u
  rw [eq_sub_iff_add_eq,add_comm]
  exact integral_add_adjacent_intervals (hf.cont.intervalIntegrable _ _)
    (hf.cont.intervalIntegrable _ _)

theorem StripTest.diff (hf : StripTest F) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 17/100) :
    |sliceE F z - sliceE F y| ≤ 3 * (z-y) := by
  have h1 := hf.short hy hyz (hz.trans (by norm_num [b,β,c]))
  have hw : wide y ≤ wide z := by unfold wide; linarith
  have h2 := hf.short (hy.trans (wide_ge hy)) hw (wide_le_b hz)
  have h3 := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hf.cont.intervalIntegrable y z)
    (hf.cont.intervalIntegrable z (wide z))
  have h4 := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hf.cont.intervalIntegrable y (wide y))
    (hf.cont.intervalIntegrable (wide y) (wide z))
  have he : sliceE F z - sliceE F y =
      (∫ u in wide y..wide z, F u) - ∫ u in y..z, F u := by
    unfold sliceE
    linarith only [h3,h4]
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h2 h1).trans ?_)
  unfold wide
  linarith

theorem StripTest.cell (hf : StripTest F) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 17/100) :
    |potE F z - potE F y - (z-y)*sliceE F y| ≤ 3*(z-y)^2 := by
  have he : potE F z - potE F y = ∫ u in y..z, sliceE F u := by
    unfold potE
    rw [← integral_add_adjacent_intervals (hf.slice.intervalIntegrable (3/100) y)
      (hf.slice.intervalIntegrable y z),add_sub_cancel_left]
  have h := norm_integral_le_of_norm_le_const (a := y) (b := z)
    (f := fun u => sliceE F u - sliceE F y) (C := 3*(z-y)) (by
      intro u hu
      rw [Set.uIoc_of_le hyz] at hu
      rw [Real.norm_eq_abs]
      exact (hf.diff hy hu.1.le (hu.2.trans hz)).trans (by linarith [hu.2]))
  rw [Real.norm_eq_abs,integral_sub (hf.slice.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_const,smul_eq_mul,
    abs_of_nonneg (sub_nonneg.mpr hyz)] at h
  rw [he]
  exact h.trans_eq (by ring)

theorem potE_end (F : ℝ → ℝ) :
    potE F (17/100) - potE F (3/100) = slab F := by simp [potE,sliceE,slab]

end PrimeGaps.Mesh
