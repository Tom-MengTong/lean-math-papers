import PrimeGaps07998.Jet
import PrimeGaps07998.GridHarm

/-! The V→V contribution has the helpful sign. For V→E only a
single rim of source indices is exceptional, independently of p. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair Radical

variable {J : ℕ} {L y z : ℝ} {k p : ℕ}

theorem V_positive (t : Grid J 0 b) (hl : 0 < L) (hyz : y ≤ z)
    (hk : 0 < k) : 0 ≤ meanT t L y z (rangeV L) k := by
  refine sum_nonneg fun p hp => mul_nonneg (prime_nonneg hl.le (base_primes _ _ hp)) ?_
  refine response_nn t full_ok.order hyz fun j _ _ h => ?_
  exact mem_Icc.mpr ⟨hk,(Nat.le_mul_of_pos_right k (base_primes _ _ hp).pos).trans (mem_Icc.mp h).2⟩

theorem T_VV (s : Grid J 0 b) (hl : 0 < L) :
    0 ≤ pairT s s L (rangeV L) (rangeV L) := by
  refine sum_nonneg fun i hi => ?_
  have h := s.slices full_ok hi
  rw [against_eq s _ (range_sub hl (h.order.trans h.right))]
  exact sum_nonneg fun _ hk => mul_nonneg (mass_nonneg hl.le _)
    (V_positive s hl h.order (mem_Icc.mp hk).1)

theorem VE_interior (t : Grid J (3/100) (17/100)) (hl : 0 < L) (hyz : y ≤ z)
    (hk : 0 < k) (hx : scale L k ≤ y-1/(J:ℝ)) :
    0 ≤ meanT t L y z (rangeE L) k := by
  refine sum_nonneg fun p hp => mul_nonneg (prime_nonneg hl.le (base_primes _ _ hp)) ?_
  refine response_nn t mid_ok.order hyz fun j hj hh h => ?_
  have h1 := ((mem_band hl).mp h).2.1
  rw [Pair.scale_mul L hk (base_primes _ _ hp).pos] at h1
  exfalso
  linarith only [hx,h1,hit_lower hh,t.thin j hj]

theorem VE_row (t : Grid J (3/100) (17/100)) (hL : 100 ≤ L) (hy : 0 ≤ y)
    (hyz : y ≤ z) (hz : z ≤ b) :
    -(z-y) * (1/(J:ℝ) + 37/L) ≤ against t L y z (rangeV L y) (rangeE L) := by
  have hl : 0 < L := by linarith
  let B := band L (y-1/(J:ℝ)) y
  have hb : B ⊆ rangeV L y := fun _ hk => mem_Icc.mpr
    ⟨((mem_band hl).mp hk).1,(mem_Ioc.mp hk).2⟩
  have hc : massSum B L ≤ 1/(J:ℝ)+37/L := by
    refine (mass_band_upper hl (sub_le_self _ (by positivity : 0 ≤ 1/(J:ℝ))) hy).trans_eq ?_
    ring
  rw [against_eq t _ (range_sub hl (hyz.trans hz))]
  refine le_trans (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr (sub_nonneg.mpr hyz))) ?_
  rw [massSum,mul_sum]
  let F := meanT t L y z (rangeE L)
  calc
    _ ≤ ∑ k ∈ B, mass L k * F k := by
      refine sum_le_sum fun k _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mean_coarse t mid_ok.order hyz hL _ _) (mass_nonneg hl.le k)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hb fun k hk h => mul_nonneg (mass_nonneg hl.le k) ?_
      have hs := mem_Icc.mp hk
      refine VE_interior t hl hyz hs.1 (le_of_not_gt fun hg => h ?_)
      exact (mem_band hl).mpr ⟨hs.1,hg,rangeV_scale hl hk⟩

theorem T_VE (s : Grid J 0 b) (t : Grid J (3/100) (17/100)) (hL : 100 ≤ L) :
    -(1/(J:ℝ)+37/L) ≤ pairT s t L (rangeV L) (rangeE L) := by
  have hl : 0 < L := by linarith
  have hc : 0 ≤ 1/(J:ℝ)+37/L := by positivity
  refine le_trans (le_of_eq (by ring)) (s.lower_sum full_ok hc (P := fun _ => 0) ?_)
  intro i hi
  have h := s.slices full_ok hi
  simpa only [sub_self,zero_sub,neg_mul] using VE_row t hL h.left h.order h.right

end PrimeGaps.Mesh
