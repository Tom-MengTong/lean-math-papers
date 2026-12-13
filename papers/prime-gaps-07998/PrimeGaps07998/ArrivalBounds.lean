import PrimeGaps07998.WindowMask
import PrimeGaps07998.PrimeBand

/-! Local prime intervals for the three losses in B. The smoothness
requirement on a shell arrival is retained until a positive majorant. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

variable {L x y z : ℝ} {K k : ℕ}

theorem W_arrivals (hl : 0 < L) (hk : scale L k ≤ b) (K : ℕ) :
    incoming K L (shellSet K L) k ≤ δ + 80/L := by
  have h1 : 0 ≤ 1/5 - scale L k := sub_nonneg.mpr (hk.trans (by norm_num [b,β,c]))
  have h2 : 1/5 - scale L k ≤ H - scale L k := by unfold H; linarith
  rw [incoming,show δ = (H - scale L k) - (1/5 - scale L k) by unfold δ; ring]
  refine prime_interval hl h1 h2 ((base_primes _).sub (filter_subset _ _)) fun p hp => ?_
  have h := mem_filter.mp (mem_filter.mp hp).2.2
  have hk' := Nat.pos_of_mul_pos_right (mem_Icc.mp h.1).1
  have ha := h.2.1
  have hb := h.2.2.1
  rw [arrival_scale hp hk'] at ha hb
  constructor <;> linarith

theorem loss_range (hl : 0 < L) (hyz : y ≤ z) (hz : z ≤ b) (hk : x ≤ scale L k) (hx : x ≤ z) (K : ℕ) :
    loss K L y z (rangeV L b) k ≤ (z-y)*((z-x) + 80/L) := by
  let S := (arrivals K (rangeV L b) k).filter fun p => b-z < scale L p
  have h0 (p : ℕ) (hp : p ∈ S) : scale L p ≤ b-x := by
    have h := (mem_filter.mp hp).1
    have ht := (mem_filter.mp h).2.2
    have hs := rangeV_scale hl ht
    rw [arrival_scale h (Nat.pos_of_mul_pos_right (mem_Icc.mp ht).1)] at hs
    linarith
  have he : loss K L y z (rangeV L b) k =
      ∑ p ∈ S, lost (c+y) (c+z) (scale L p) * primeWeight L p := by
    refine (sum_subset (filter_subset _ _) fun p hp hn => ?_).symm
    have h : scale L p ≤ b-z := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    rw [lost_zero (by linarith : c+y ≤ c+z) (by unfold b at h; linarith : scale L p ≤ β-(c+z)),
      zero_mul]
  rw [he]
  have hh : LocalMass.AllPrime S := (base_primes K).sub ((filter_subset _ _).trans
    (filter_subset _ _))
  have h1 := prime_interval hl (show 0 ≤ b-z by linarith) (by linarith : b-z ≤ b-x) hh
    (fun p hp => ⟨(mem_filter.mp hp).2,h0 p hp⟩)
  rw [show b-x-(b-z) = z-x by ring] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hyz))
  rw [mul_sum]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ((lost_le _ _ _).trans_eq (by ring))
    (prime_nonneg hl.le (hh p hp))

end PrimeGaps.Pair
