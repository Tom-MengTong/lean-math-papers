import PrimeGaps07998.UnitOverlap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact energy of the translated intervals and the sharp support
factor in Cauchy's inequality. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips.Overlap
open Set MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} (s : Finset ι) (d : ι → ℝ) (z : ι → ℂ)

def bars (x : ℝ) := ∑ i ∈ s, bar (d i) (z i) x
def energy (x : ℝ) := ∑ i ∈ s, ∑ j ∈ s, pair (d i) (d j) (z i) (z j) x
def bilinear := ∑ i ∈ s, ∑ j ∈ s, z i*conj (z j)*(max (1-|d i-d j|) 0:ℝ)

theorem bars_int : Integrable (bars s d z) :=
  integrable_finsetSum s (fun _ _ => bar_int _ _)

theorem bars_value : (∫ x, bars s d z x) = ∑ i ∈ s, z i := by
  unfold bars
  rw [integral_finsetSum s (fun _ _ => bar_int _ _)]
  simp only [bar_eq]

theorem energy_int : Integrable (energy s d z) :=
  integrable_finsetSum s fun _ _ => integrable_finsetSum s fun _ _ => pair_int _ _ _ _

theorem energy_value : (∫ x, energy s d z x) = bilinear s d z := by
  unfold energy bilinear
  rw [integral_finsetSum s (fun _ _ => integrable_finsetSum s fun _ _ => pair_int _ _ _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum s (fun _ _ => pair_int _ _ _ _)]
  simp only [pair_value]

theorem energy_eq : (fun x => ‖bars s d z x‖^2) =
    fun x => RCLike.re (energy s d z x) := by
  funext x
  have hh : energy s d z x = bars s d z x * conj (bars s d z x) := by
    simp only [energy,pair,bars,map_sum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [hh,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_re _).symm

theorem cost {L : ℝ} (hl : 0 < L) (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i+1 ≤ L) :
    ‖∑ i ∈ s, z i‖^2 ≤ L*(bilinear s d z).re := by
  have hs (x : ℝ) (hx : x ∉ Icc 0 L) : bars s d z x = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    exact indicator_of_notMem (fun hm => hx (Icc_subset_Icc (hd i hi).1 (hd i hi).2 hm)) _
  have he := energy_int s d z
  have hw : Integrable (fun x => ‖bars s d z x‖^2) := by
    rw [energy_eq]; exact he.re
  have hh := cauchy hl (bars_int s d z) hw hs
  rw [bars_value,energy_eq,integral_re he,energy_value] at hh
  exact hh

end PrimeGaps.Strips.Overlap
