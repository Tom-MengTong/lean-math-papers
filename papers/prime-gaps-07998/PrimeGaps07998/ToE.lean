import PrimeGaps07998.FromV

/-! On E→E, a negative response forces the unshifted k to be below
the target's inner edge. This gives one prime interval regardless of
the number of target labels. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair Radical

def capE (x : ℝ) := max (17/100-x) 0

variable {J : ℕ} {L y z : ℝ} {k p : ℕ}

theorem EE_support (t : Grid J (3/100) (17/100)) (hl : 0 < L) (hyz : y ≤ z)
    (hk : 0 < k) (hp : p.Prime)
    (he : responseAt t L y z (rangeE L) k p < 0) :
    max (scale L k-z) 0 < scale L p ∧ scale L p ≤ 17/100-y := by
  have ht : 0 < scale L p :=
    div_pos (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)) hl
  by_contra h
  refine (not_le.mpr he) (response_nn t mid_ok.order hyz fun j hj hh hm => ?_)
  have hu := ((mem_band hl).mp hm).2.2
  rw [Pair.scale_mul L hk hp.pos] at hu
  refine (mem_band hl).mpr ⟨hk,?_,by linarith only [hu,ht]⟩
  refine lt_of_not_ge fun h1 => h ⟨max_lt (by linarith only [h1,hit_upper hh]) ht,?_⟩
  linarith only [hit_lower hh,(t.inside j hj).2.2]

theorem EE_member (t : Grid J (3/100) (17/100)) (hl : 0 < L) (hyz : y ≤ z)
    (hk : 0 < k) :
    -(z-y)*(capE (scale L k) + (z-y) + 80/L) ≤ meanT t L y z (rangeE L) k := by
  let g := responseAt t L y z (rangeE L) k
  let P := (low (cutoff L H)).filter fun p => g p < 0
  have hP : LocalMass.AllPrime P := (base_primes _).sub (filter_subset _ _)
  have hb := prime_clip hl (le_max_right (scale L k-z) 0) hP
    (fun p hp => EE_support t hl hyz hk (hP p hp) (mem_filter.mp hp).2)
  have hc : max (17/100-y-max (scale L k-z) 0) 0 ≤ capE (scale L k)+(z-y) := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hyz))
    unfold capE
    linarith only [le_max_left (scale L k-z) 0,le_max_left (17/100-scale L k) 0]
  have hd := mul_le_mul_of_nonpos_left (hb.trans (add_le_add_left hc (80/L)))
    (neg_nonpos.mpr (sub_nonneg.mpr hyz))
  rw [mul_sum] at hd
  let F := fun p => primeWeight L p * g p
  refine hd.trans (le_trans (b := ∑ p ∈ P, F p) ?_ ?_)
  · refine sum_le_sum fun p hp => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (response_coarse t mid_ok.order hyz L _ k p)
      (prime_nonneg hl.le (hP p hp))
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp hn =>
      mul_nonneg (prime_nonneg hl.le (base_primes _ _ hp)) ?_
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hp,h⟩)

end PrimeGaps.Mesh
