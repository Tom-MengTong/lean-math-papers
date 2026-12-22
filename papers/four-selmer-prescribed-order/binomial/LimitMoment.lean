import PrescribedOrder
open Finset
noncomputable section
namespace FourSelmer.Flip

lemma mu_rec (j : ℕ) :
    ((2:ℝ)^(j+1)-1)*mu (j+1) = 2*mu j := by
  have hd : (0:ℝ) < (D j:ℝ) := lt_of_lt_of_le (by norm_num) (D_bounds.1 j)
  have he : (D (j+1):ℝ) = (D j:ℝ)*(1-(2:ℝ)⁻¹^(j+1)) := by
    simp [D,prod_range_succ]
  have hv : (2:ℝ)^(j+1)-1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num) (by omega)))
  unfold mu
  rw [he,Nat.choose_succ_succ j 1,Nat.choose_one_right,pow_add ((2:ℝ)⁻¹),inv_pow _ (j+1),
    show (1:ℝ)-((2:ℝ)^(j+1))⁻¹ = (2^(j+1)-1)/2^(j+1) by field_simp]
  rw [inv_pow _ j]
  field_simp
  ring

theorem weighted_mu : HasSum (fun j => (2:ℝ)^j*mu j) 3 := by
  have hu : HasSum (fun j => ((2:ℝ)^j-1)*mu j) 2 := by
    rw [←hasSum_nat_add_iff' 1]
    simp only [mu_rec]
    simpa using mu_mass.mul_left (2:ℝ)
  have h := hu.add mu_mass
  convert h using 1
  · ext j
    simp [sub_mul]
  · norm_num
#print axioms weighted_mu
end FourSelmer.Flip
