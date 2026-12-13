import PrimeGaps07998.Sawtooth

/-! Keeping both signs of the frequencies for complex weights. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {s : Finset ι} {v u : ι → ℂ} {C : ℝ}

theorem im_mass (hp : ‖∑ i ∈ s, v i * u i‖ ≤ C)
    (hm : ‖∑ i ∈ s, conj (v i) * u i‖ ≤ C) :
    ‖∑ i ∈ s, v i * ((u i).im:ℂ)‖ ≤ C := by
  have he : (∑ i ∈ s, v i * ((u i).im:ℂ)) =
      ((∑ i ∈ s, v i * u i) - conj (∑ i ∈ s, conj (v i) * u i)) / (2*Complex.I) := by
    simp only [Complex.im_eq_sub_conj,map_sum,map_mul,starRingEnd_self_apply,
      mul_div_assoc',mul_sub]
    rw [← sum_div,sum_sub_distrib]
  rw [he,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num,mul_one,div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

theorem complex_total {Y Z : ι → ℝ} {J : ℕ} (hj : 0 < J)
    (h : ∀ i ∈ s, 0 ≤ Y i ∧ 0 ≤ Z i)
    (hp : ‖∑ i ∈ s, v i * delta J (Y i) (Z i)‖ ≤ C)
    (hm : ‖∑ i ∈ s, conj (v i) * delta J (Y i) (Z i)‖ ≤ C) :
    ‖∑ i ∈ s, v i * (Sharp.saw (Y i) (Z i):ℂ)‖ ≤
      C + ∑ i ∈ s, ‖v i‖ * (charge J (Y i) + charge J (Z i)) := by
  let T := ∑ i ∈ s, v i * ((delta J (Y i) (Z i)).im:ℂ)
  let S := ∑ i ∈ s, v i * (Sharp.saw (Y i) (Z i):ℂ)
  have ht : ‖T‖ ≤ C := im_mass hp hm
  have hs : ‖S+T‖ ≤ ∑ i ∈ s, ‖v i‖ * (charge J (Y i) + charge J (Z i)) := by
    unfold S T
    rw [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
    rw [← mul_add,← Complex.ofReal_add,delta_im,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (paired_error hj (h i hi).1 (h i hi).2) (norm_nonneg _)
  have hh := norm_sub_le T (S+T)
  rw [show T-(S+T) = -S by abel,norm_neg] at hh
  exact hh.trans (add_le_add ht hs)

end PrimeGaps.Fejer
