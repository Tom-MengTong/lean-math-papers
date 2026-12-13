import PrimeGaps07998.PrimeMeasure
import PrimeGaps07998.Geometry

/-!
# Integrating an increasing function against the prefix mass

The cumulative mass through k already covers x_{k+1}. Compare the
integrals on each consecutive segment, then take a final partial step
to the *real* endpoint. This also treats the atom at k=1.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset intervalIntegral

theorem nextMass {L : ℝ} (hl : 0 < L) (k : ℕ) :
    scale L (k+1) ≤ massSum (ids k) L := by
  have he : ∀ n, mass L n = unscaled n / L := fun n => by
    rw [mass,unscaled,mul_comm L,div_mul_eq_div_div]
  rw [scale,massSum]
  simp only [he,← sum_div]
  exact div_le_div_of_nonneg_right ((log_add_one_le_harmonic k).trans (unscaled_bounds k).1) hl.le

theorem scale_step {L : ℝ} (hl : 0 < L) (n : ℕ) : scale L n ≤ scale L (n+1) := by
  rcases n with _|n
  · simp [scale]
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ _))) hl.le

theorem segment {x y B M : ℝ} {F : ℝ → ℝ}
    (hc : Continuous F) (hm : MonotoneOn F (Set.Icc 0 B))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ B) (hM : y ≤ M) :
    (∫ u in (0:ℝ)..x, F u) + F x * (M - x) ≤
      (∫ u in (0:ℝ)..y, F u) + F y * (M - y) := by
  have hi : (∫ u in x..y, F x) ≤ ∫ u in x..y, F u :=
    integral_mono_on hxy (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      fun u hu => hm ⟨hx,hxy.trans hy⟩ ⟨hx.trans hu.1,hu.2.trans hy⟩ hu.1
  rw [integral_const,smul_eq_mul] at hi
  have ht := mul_le_mul_of_nonneg_right (hm ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy)
    (sub_nonneg.mpr hM)
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x y)]
  linarith only [hi,ht]

theorem discrete_upper {L B : ℝ} (hl : 0 < L) {F : ℝ → ℝ}
    (hc : Continuous F) (hm : MonotoneOn F (Set.Icc 0 B)) (k : ℕ) (hk : scale L k ≤ B) :
    ∑ n ∈ ids k, mass L n * F (scale L n) ≤
      (∫ u in (0:ℝ)..scale L k, F u) + F (scale L k) * (massSum (ids k) L - scale L k) := by
  induction k with
  | zero => simp [scale,ids,massSum]
  | succ k ih =>
    have hh := scale_step hl k
    have h0 : 0 ≤ scale L k := div_nonneg (Real.log_natCast_nonneg _) hl.le
    have hs := (ih (hh.trans hk)).trans (segment hc hm h0 hh hk (nextMass hl k))
    have he : massSum (ids (k+1)) L = massSum (ids k) L + mass L (k+1) :=
      sum_Icc_succ_top (by omega) _
    rw [he,ids,sum_Icc_succ_top (by omega : 1 ≤ k+1)]
    unfold ids at hs
    linarith only [hs]

theorem quadrature {L B : ℝ} (hl : 0 < L) (hb : 0 ≤ B) {F : ℝ → ℝ}
    (hc : Continuous F) (hm : MonotoneOn F (Set.Icc 0 B)) (hp : 0 ≤ F B) :
    ∑ n ∈ ids (cutoff L B), mass L n * F (scale L n) ≤
      (∫ u in (0:ℝ)..B, F u) + F B * (37/L) := by
  let k := cutoff L B
  have h0 : 0 ≤ scale L k := div_nonneg (Real.log_natCast_nonneg _) hl.le
  have hk : scale L k ≤ B := (le_cutoff hl (cutoff_pos hl.le hb)).mp le_rfl
  have he := segment hc hm h0 hk le_rfl (mass_prefix_lower hl B)
  refine ((discrete_upper hl hc hm k hk).trans he).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr
    (mass_prefix_upper hl hb)) hp) _

end PrimeGaps.Pair
