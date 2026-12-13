import PrimeGaps07998.FromV

/-! For E→V use the full actual prime interval on which every
target cell reached sees k and none sees kp. Charge the source rim
x ≤ z separately. No limiting density is used in this argument. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair Radical

variable {J : ℕ} {L y z : ℝ} {k p : ℕ}

theorem EV_response (t : Grid J 0 b) (hl : 0 < L) (h : Slice y z)
    (hk : 0 < k) (hx : z < scale L k)
    (hp : p ∈ primesIn L (scale L k-y+1/(J:ℝ)) (b-z)) :
    z-y ≤ responseAt t L y z (rangeV L) k p := by
  obtain ⟨hp',h1,h2⟩ := (mem_primesIn hl).mp hp
  have ho : overlap y z 0 b (scale L p) = z-y :=
    overlap_full h.order (by
      have hn : 0 ≤ scale L p := div_nonneg (Real.log_natCast_nonneg _) hl.le
      linarith only [hn,h.left]) (by linarith only [h2])
  refine le_trans (le_of_eq (by rw [ho,mul_one]))
    (response_lower t full_ok.order h.order (C := 1) (p := p) (L := L) ?_)
  intro j hj hh
  have ha : k ∈ rangeV L (t.lo j) := by
    exact mem_Icc.mpr ⟨hk,(le_cutoff hl hk).mpr (by linarith only [hit_lower hh,t.thin j hj,h1])⟩
  have hb : k*p ∉ rangeV L (t.lo j) := by
    intro hm
    have hc := rangeV_scale hl hm
    rw [Pair.scale_mul L hk hp'.pos] at hc
    linarith only [hx,hc,hit_upper hh]
  simp [flag,ha,hb]

theorem EV_interior (t : Grid J 0 b) (hl : 0 < L) (h : Slice y z)
    (hk : 0 < k) (hx : z < scale L k) :
    (z-y)*(b-scale L k-(2/(J:ℝ)+80/L)) - (z-y)^2 ≤ meanT t L y z (rangeV L) k := by
  let a := scale L k-y+1/(J:ℝ)
  have h0 : 0 ≤ a := add_nonneg (sub_nonneg.mpr (h.order.trans hx.le)) (by positivity)
  have h1 : primesIn L a (b-z) ⊆ low (cutoff L H) := by
    intro p hp
    obtain ⟨hp',_,hz⟩ := (mem_primesIn hl).mp hp
    have ht : scale L p ≤ H := by
      linarith only [hz,h.left,h.order,show b ≤ H by norm_num [H,b,β,c]]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le,(le_cutoff hl hp'.pos).mpr ht⟩,hp'⟩
  have h2 : b-z-a-80/L ≤ ∑ p ∈ primesIn L a (b-z), primeWeight L p := by
    by_cases ha : a ≤ b-z
    · linarith only [(abs_le.mp (prime_band hl h0 ha)).1]
    refine le_trans ?_ (sum_nonneg fun p hp =>
      prime_nonneg hl.le ((mem_primesIn hl).mp hp).1)
    linarith only [ha,show 0 ≤ (80:ℝ)/L by positivity]
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h.order)
  rw [sum_mul] at h3
  let F := fun p => primeWeight L p * responseAt t L y z (rangeV L) k p
  calc
    _ ≤ (b-z-a-80/L) * (z-y) := by
      unfold a
      have hh := mul_nonneg (sub_nonneg.mpr h.order) (show 0 ≤ 1/(J:ℝ) by positivity)
      rw [show (2:ℝ)/J = 2*(1/J) by ring]
      linarith only [hh]
    _ ≤ ∑ p ∈ primesIn L a (b-z), F p := by
      exact h3.trans (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (EV_response t hl h hk hx hp) (prime_nonneg hl.le ((mem_primesIn hl).mp hp).1))
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg h1 fun p hp _ =>
        mul_nonneg (prime_nonneg hl.le (base_primes _ _ hp)) ?_
      refine response_nn t full_ok.order h.order fun j _ _ ht => ?_
      exact mem_Icc.mpr ⟨hk,(Nat.le_mul_of_pos_right k (base_primes _ _ hp).pos).trans
        (mem_Icc.mp ht).2⟩

end PrimeGaps.Mesh
