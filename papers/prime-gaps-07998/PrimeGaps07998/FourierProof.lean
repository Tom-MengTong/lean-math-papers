import PrimeGaps07998.Arc
import PrimeGaps07998.Fold
import PrimeGaps07998.CellData
import PrimeGaps07998.PhaseData
import PrimeGaps07998.Witness

/-!
# Kernel certificate for the original polygon

The bills have denominator 10^9. All charge denominators are removed
by exact equalities before adding the common absolute error 20000/10^12.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier
open MeasureTheory Finset
namespace Cert

theorem sum_check (v : ℕ) (hc : Bill 0 128 v) :
    (∑ i ∈ range 128, (checkCell i : ℝ)) ≤
      ((v:ℝ) / 10^9 * ((N:ℝ)*D*unit)) * ((L:ℝ)*base) := by
  simp only [Bill,nsum_eq,zero_add] at hc
  have ht := (Nat.cast_le (α := ℝ)).mpr hc
  simp only [cap,den,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum] at ht
  linarith only [ht]

theorem total_area (h : PhaseBatch 0 512) (v : ℕ) (hc : Bill 0 128 v) :
    (N:ℝ)*D * (∫ t in (0:ℝ)..1, |poly nodes t|) ≤
      (v:ℝ) / 10^9 * ((N:ℝ)*D*unit) + 128*(2*(D:ℝ)*20000) := by
  rw [← area_sum]
  refine (sum_le_sum (s := range 128) (fun i _ => area_upper h i)).trans ?_
  rw [sum_add_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  exact add_le_add_left ((div_le_iff₀ (mul_pos posL posBase)).mpr (sum_check v hc)) _

end Cert

open Cert in
theorem norm_certified : (data witness).norm ≤ 749596982 / 10^9 := by
  have h := total_area rotations _ cells
  rw [norm_witness,div_le_iff₀ posUnit]
  norm_num [N,D,unit] at h ⊢
  linarith only [h]

theorem certified_witness : WitnessBounds (data witness) :=
  witness_bounds (norm_certified.trans (by norm_num))

end PrimeGaps.Fourier
