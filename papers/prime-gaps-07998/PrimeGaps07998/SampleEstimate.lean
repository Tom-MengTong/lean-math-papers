import PrimeGaps07998.Sample
import PrimeGaps07998.Curvature
import PrimeGaps07998.Fold

/-!
# Reduction of the L¹ estimate to a single unweighted finite sum

The sample bound, distinguished from the interpolation charge, is
stated on the real cosine polynomial at the exact rational mesh.
-/
noncomputable section
namespace PrimeGaps.Fourier
open Quad
open scoped Real

def SampleBound : Prop :=
  sample (poly nodes) grid / unit ≤ 74959688984412402208 / 10^20

theorem norm_sample (l : List ℤ) {G : ℕ} (hG : 0 < G) :
    (data (polygon l)).norm ≤ sample (poly l) G / unit +
      (8 * π^2 * ↑(weightSum 0 l))/(12 * (G:ℝ)^2 * unit) := by
  rw [norm_polygon,← div_div,← add_div]
  exact div_le_div_of_nonneg_right
    (integral_sample (poly_cont _) (poly_period _) (poly_bend _).lifted hG) (Nat.cast_nonneg _)

theorem interpolation_charge :
    (8 * π^2 * ↑(weightSum 0 nodes))/(12 * (grid:ℝ)^2 * unit) ≤
      21753036725997 / 10^20 := by
  have hm : 0 < (grid:ℝ) := by norm_num [grid]
  have hu : 0 < (unit:ℝ) := by norm_num [unit]
  have hp : π ≤ (3141592654:ℝ)/10^9 := by linarith only [Real.pi_lt_d20]
  have hp2 := pow_le_pow_left₀ Real.pi_pos.le hp 2
  have hh := (Nat.cast_le (α := ℝ)).mpr curvature_nodes
  generalize weightSum 0 nodes = k at hh ⊢
  push_cast at hh
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by norm_num : (0:ℝ) ≤ 8))
      (Nat.cast_nonneg k)) (by positivity : 0 ≤ 12*(grid:ℝ)^2*unit)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hh]

theorem SampleBound.norm (hs : SampleBound) :
    (data witness).norm ≤ (74959688984412402208 + 21753036725997) / 10^20 := by
  rw [add_div]
  exact (norm_sample nodes (G := grid) (by norm_num [grid])).trans
    (add_le_add hs interpolation_charge)

theorem SampleBound.bounds (hs : SampleBound) : WitnessBounds (data witness) :=
  witness_bounds hs.norm

end PrimeGaps.Fourier
