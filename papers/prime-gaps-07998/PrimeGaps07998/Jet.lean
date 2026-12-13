import PrimeGaps07998.GridCost

/-! Reassemble all target cells for one source integer and one prime.
Only after this reassembly do we take a one-sided bound. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair Radical

variable {J : ℕ} {a r L y z : ℝ} {p k : ℕ} {T : Mask}

def responseAt (s : Grid J a r) (L y z : ℝ) (T : Mask) (k p : ℕ) :=
  ∑ j ∈ s.keys, overlap y z (s.lo j) (s.hi j) (scale L p) *
    (flag (T (s.lo j)) k - flag (T (s.lo j)) (k*p))

def meanT (s : Grid J a r) (L y z : ℝ) (T : Mask) (k : ℕ) :=
  ∑ p ∈ low (cutoff L H), primeWeight L p * responseAt s L y z T k p

theorem against_eq (s : Grid J a r) (T : Mask) {X : Finset ℕ}
    (hx : X ⊆ ids (cutoff L H)) (y z : ℝ) :
    against s L y z X T = ∑ k ∈ X, mass L k * meanT s L y z T k := by
  simp only [against,tile,drift_own hx,meanT,responseAt,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem response_lower (s : Grid J a r) (ha : a ≤ r) (hyz : y ≤ z) {C : ℝ}
    (h : ∀ j ∈ s.keys, 0 < overlap y z (s.lo j) (s.hi j) (scale L p) →
      C ≤ flag (T (s.lo j)) k - flag (T (s.lo j)) (k*p)) :
    overlap y z a r (scale L p)*C ≤ responseAt s L y z T k p := by
  rw [← s.cover ha hyz,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rcases (overlap_nonneg y z (s.lo j) (s.hi j) (scale L p)).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h j hj he) he.le

theorem response_coarse (s : Grid J a r) (ha : a ≤ r) (hyz : y ≤ z)
    (L : ℝ) (T : Mask) (k p : ℕ) : -(z-y) ≤ responseAt s L y z T k p := by
  refine le_trans ?_ (response_lower s ha hyz (C := -1) (T := T) (k := k)
    (p := p) (L := L) ?_)
  · linarith only [overlap_le hyz a r (scale L p)]
  intro j _ _
  unfold flag
  split_ifs <;> norm_num

theorem measure_small (hL : 100 ≤ L) :
    ∑ p ∈ low (cutoff L H), primeWeight L p ≤ 1 := by
  have he : 42/L ≤ 42/100 := by gcongr
  refine (prime_prefix (by linarith : 0 < L) (by norm_num [H] : 0 ≤ H)).2.trans ?_
  unfold H
  linarith only [he]

theorem mean_coarse (s : Grid J a r) (ha : a ≤ r) (hyz : y ≤ z) (hL : 100 ≤ L)
    (T : Mask) (k : ℕ) : -(z-y) ≤ meanT s L y z T k := by
  have hl : 0 < L := by linarith
  calc
    _ ≤ (∑ p ∈ low (cutoff L H), primeWeight L p) * (-(z-y)) := by
      rw [mul_neg]
      exact neg_le_neg (mul_le_of_le_one_left (sub_nonneg.mpr hyz) (measure_small hL))
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (response_coarse s ha hyz L T k p) (prime_nonneg hl.le (base_primes _ _ hp))

theorem response_nn (s : Grid J a r) (ha : a ≤ r) (hyz : y ≤ z)
    (h : ∀ j ∈ s.keys, 0 < overlap y z (s.lo j) (s.hi j) (scale L p) →
      k*p ∈ T (s.lo j) → k ∈ T (s.lo j)) :
    0 ≤ responseAt s L y z T k p := by
  rw [← mul_zero (overlap y z a r (scale L p))]
  refine response_lower s ha hyz fun j hj hh => ?_
  have ht := h j hj hh
  by_cases hk : k*p ∈ T (s.lo j)
  · simp [flag,hk,ht hk]
  simp only [flag,hk,ite_false]
  split <;> norm_num

end PrimeGaps.Mesh
