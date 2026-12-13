import PrimeGaps07998.Nodes
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Positive areas under a linear segment
The proof integrates on both sides of the actual crossing. In particular a
cell with endpoints of opposite signs is not charged a full trapezoid.
-/
noncomputable section
open MeasureTheory Set
namespace PrimeGaps.Fourier

def line (u v t : ℝ) := u + (v - u) * t

@[simp] theorem line_zero (u v : ℝ) : line u v 0 = u := by simp [line]
@[simp] theorem line_one (u v : ℝ) : line u v 1 = v := by simp [line]
@[fun_prop] theorem continuous_line (u v : ℝ) : Continuous (line u v) := by
  unfold line
  fun_prop

theorem line_area (u v c : ℝ) :
    (∫ t in (0 : ℝ)..c, line u v t) = c * u + (v - u) * c^2/2 := by
  unfold line
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((show Continuous (fun x : ℝ => (v-u) * x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,integral_id]
  simp only [smul_eq_mul]
  ring

def positiveArea (u v : ℝ) := 2 * ∫ t in (0 : ℝ)..1, max (line u v t) 0

theorem area_comm (u v : ℝ) : positiveArea u v = positiveArea v u := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x => max (line v u x) 0) 1
  rw [sub_self,sub_zero] at h
  unfold positiveArea
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 1
  unfold line
  ring

theorem area_cross {u v : ℝ} (hu : 0 < u) (hv : v < 0) :
    positiveArea u v = u^2 / (u - v) := by
  let c := u / (u - v)
  have hd : 0 < u - v := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hl : c ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : (u - v) * c = u := by unfold c; field_simp
  have hi := ((continuous_line u v).max (continuous_const (y := (0 : ℝ)))).intervalIntegrable
    (μ := volume)
  have h₁ : (∫ t in (0 : ℝ)..c, max (line u v t) 0) = ∫ t in (0 : ℝ)..c, line u v t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hc]
    intro t ht
    exact max_eq_left (by unfold line; linarith [mul_le_mul_of_nonneg_left ht.2 hd.le])
  have h₂ : (∫ t in c..1, max (line u v t) 0) = ∫ _ in c..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hl]
    intro t ht
    exact max_eq_right (by unfold line; linarith [mul_le_mul_of_nonneg_left ht.1 hd.le])
  unfold positiveArea
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c 1), h₁, h₂, line_area,
    intervalIntegral.integral_zero, add_zero]
  unfold c
  field_simp
  ring

theorem area_neg {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) : positiveArea u v = 0 := by
  have h : (∫ t in (0 : ℝ)..1, max (line u v t) 0) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact max_eq_right (by
      unfold line
      linarith [mul_nonpos_of_nonpos_of_nonneg hu (sub_nonneg.mpr ht.2),
        mul_nonpos_of_nonpos_of_nonneg hv ht.1])
  rw [positiveArea,h,intervalIntegral.integral_zero,mul_zero]

theorem area_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : positiveArea u v = u + v := by
  have h : (∫ t in (0 : ℝ)..1, max (line u v t) 0) = ∫ t in (0 : ℝ)..1, line u v t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact max_eq_left (by unfold line
                          linarith [mul_nonneg hu (sub_nonneg.mpr ht.2), mul_nonneg hv ht.1])
  rw [positiveArea,h,line_area]
  ring

-- Conversion of the exact integrals to upper integer bounds.
theorem scale_pos : 0 < (areaScale : ℝ) := by norm_num [areaScale]

theorem cross_up {u v : ℤ} (hu : 0 < u) (hv : v < 0) :
    positiveArea u v * areaScale ≤
      ((u.toNat ^ 2 * areaScale / (u - v).natAbs + 1 : ℕ) : ℝ) := by
  have h : 0 < u - v := by omega
  have hd : (0 : ℝ) < (u : ℝ) - (v : ℝ) := by exact_mod_cast h
  have h₁ : (↑u.toNat : ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg hu.le
  have h₂ : (↑(u - v).natAbs : ℝ) = u - (v : ℝ) := by
    rw [Nat.cast_natAbs,abs_of_pos h, Int.cast_sub]
  have h₃ := Nat.lt_div_mul_add (a := u.toNat ^ 2 * areaScale) (Int.natAbs_pos.mpr h.ne')
  have h₄ := (Nat.cast_lt (α := ℝ)).mpr h₃
  rw [area_cross (by exact_mod_cast hu : (0 : ℝ) < u) (by exact_mod_cast hv : (v : ℝ) < 0),
    div_mul_eq_mul_div, div_le_iff₀ hd]
  rw [Nat.cast_add, Nat.cast_one,add_mul,one_mul]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,h₁,h₂] at h₄
  exact h₄.le

theorem area_bound (u v : ℤ) : positiveArea u v * areaScale ≤ areaUp u v := by
  unfold areaUp
  split
  · rename_i h
    obtain ⟨hu,hv⟩ := max_le_iff.mp h
    rw [area_neg (by exact_mod_cast hu : (u : ℝ) ≤ 0) (by exact_mod_cast hv : (v : ℝ) ≤ 0)]
    simp
  · rename_i h
    split
    · rename_i h'
      obtain ⟨hu,hv⟩ := le_min_iff.mp h'
      rw [area_pos (by exact_mod_cast hu : (0 : ℝ) ≤ u) (by exact_mod_cast hv : (0 : ℝ) ≤ v),
        Nat.cast_mul,show (((u+v).toNat : ℕ) : ℝ) = (u : ℝ) + v by
          exact_mod_cast Int.toNat_of_nonneg (add_nonneg hu hv)]
    · rename_i h'
      rcases le_total v u with vh|uh
      · rw [max_eq_left vh] at *
        rw [min_eq_right vh] at h'
        exact cross_up (by omega) (by omega)
      · rw [max_eq_right uh] at *
        rw [min_eq_left uh] at h'
        rw [area_comm,← neg_sub v u, Int.natAbs_neg]
        exact cross_up (by omega) (by omega)
end PrimeGaps.Fourier
