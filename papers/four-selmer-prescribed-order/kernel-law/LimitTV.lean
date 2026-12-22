import LimitLaw
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)

lemma limit_range (r N : ℕ) :
    ∑ j ∈ range N, |(law r j:ℝ) - parityLaw r j| ≤ 4/3*q^r := by
  have ha : Tendsto (fun n : ℕ => ∑ j ∈ range N, |(law r j:ℝ) - (law (r+2*n) j:ℝ)|)
      atTop (𝓝 (∑ j ∈ range N, |(law r j:ℝ) - parityLaw r j|)) :=
    tendsto_finsetSum _ fun j _ => (tendsto_const_nhds.sub (law_limit r j)).abs
  apply le_of_tendsto ha
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu := same_parity r (r+2*n) (r+2*n+1) (by omega) (by omega) (by omega)
  have hv : ∑ j ∈ range N, |law r j - law (r+2*n) j| ≤ 4/3*((2:ℚ)⁻¹)^r := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N ≤ r+2*n+1))
      (fun _ _ _ => abs_nonneg _))
    exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))
  have hc := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at hc
  exact hc

theorem limit_l1 (r : ℕ) :
    ∑' j, |(law r j:ℝ) - parityLaw r j| ≤ 4/3*q^r :=
  Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (limit_range r)

lemma parity_nonneg (r j : ℕ) : 0 ≤ parityLaw r j :=
  ge_of_tendsto (law_limit r j) (Eventually.of_forall fun n => by
    exact_mod_cast law_nonneg (r+2*n) j)

theorem parity_mass (r : ℕ) : HasSum (parityLaw r) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (parity_nonneg r) 1).mpr
  let k (n : ℕ) := r%2+2*((n-2)/2)
  have ht : Tendsto k atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (m+4)).mono fun n hn => by unfold k; omega
  have hv : Tendsto (fun n => (4:ℝ)/3*q^(k n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ)/3)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ q) (by norm_num : q < 1)).comp ht)
  have hb : ∀ᶠ n in atTop, |1 - ∑ j ∈ range n, parityLaw r j| ≤ 4/3*q^(k n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have he : parityLaw r = parityLaw (k n) := by
      funext j
      unfold parityLaw
      rw [show (k n)%2 = r%2 by unfold k; omega]
    have hm : ∑ j ∈ range n, (law (k n) j:ℝ) = 1 := by
      exact_mod_cast mass (k n) n (by unfold k; omega)
    rw [he,← hm,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (limit_range _ _)
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub hv
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).add hv
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · exact hb.mono fun n h => by linarith [(abs_le.mp h).2]
  · exact hb.mono fun n h => by linarith [(abs_le.mp h).1]

#print axioms parity_mass
#print axioms limit_l1
end FourSelmer.Flip
