import PrimeGaps07998.WindowB

/-! Discrete shell losses, before any averaging. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

def loss (K : ℕ) (L y z : ℝ) (S : Finset ℕ) (k : ℕ) :=
  ∑ p ∈ arrivals K S k, lost (c+y) (c+z) (scale L p) * primeWeight L p

def response (K : ℕ) (L y z : ℝ) (S : Finset ℕ) (k : ℕ) :=
  (z-y) * tilt L k * flag S k - loss K L y z S k

variable {K k : ℕ} {L y z u : ℝ} {S T : Finset ℕ}

theorem sum_on_mask (ht : T ⊆ ids K) (F : Column) :
    (∑ k ∈ ids K, F k * flag T k) = ∑ k ∈ T, F k := by
  have hh : (ids K).filter (· ∈ T) = T := by rw [filter_mem_eq_inter,inter_eq_right.mpr ht]
  conv_rhs => lhs; rw [← hh]
  simp only [sum_filter,flag,mul_ite,mul_one,mul_zero]

theorem mask_B_eq (hs : S ⊆ ids K) (ht : T ⊆ ids K) (L y z : ℝ) :
    mainB K L (c+y) (c+z) (flag S) (flag T) =
      ∑ k ∈ T, mass L k * response K L y z S k := by
  unfold mainB tilted
  rw [sum_on_mask ht]
  simp only [diag,sum_on_mask ht,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold response loss
  rw [mul_sub]
  congr 1
  · ring
  · rw [arrivals,sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [flag_lift hs]
    split <;> ring

theorem B_mask (hL : 100 ≤ L) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ b)
    (hs : S ⊆ ids (cutoff L H)) (ht : T ⊆ ids (cutoff L H)) :
    |cost (cutoff L β) L (whole S L) (cell L y z T) -
      ∑ k ∈ T, mass L k * response (cutoff L H) L y z S k| ≤ 2644/L := by
  have hw : GoodWindow (c+y) (c+z) := ⟨by linarith,by linarith,by unfold b at hz; linarith⟩
  have he := B hL hw (flag_small _ S) (flag_small _ T)
  dsimp only at he
  rw [flag_whole hs,flag_whole ht,mask_B_eq hs ht] at he
  exact he

theorem loss_bound (hl : 0 < L) (y z : ℝ) (S : Finset ℕ) (K k : ℕ) :
    loss K L y z S k ≤ (z-y) * incoming K L S k := by
  rw [loss,incoming,mul_sum]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_
    (prime_nonneg hl.le (base_primes K p (mem_filter.mp hp).1))
  exact (lost_le _ _ _).trans_eq (by ring)

theorem loss_all (hy : scale L k ≤ y) (z : ℝ) (K : ℕ) :
    loss K L y z (shellSet K L) k = (z-y) * incoming K L (shellSet K L) k := by
  rw [loss,incoming,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_filter.mp (mem_filter.mp hp).2.2
  have hk : 0 < k := Nat.pos_of_mul_pos_right (mem_Icc.mp h.1).1
  have hh := h.2.1
  rw [arrival_scale hp hk] at hh
  rw [lost_all (by linarith only [hy,hh,show β - c ≤ 1/5 by norm_num [β,c]] :
    β-(c+y) ≤ scale L p)]
  ring

end PrimeGaps.Pair
