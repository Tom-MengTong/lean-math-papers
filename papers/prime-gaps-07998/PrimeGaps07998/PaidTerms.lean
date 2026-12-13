import PrimeGaps07998.QuotientCost

/-! Two uniform bills. The first one uses the literal Möbius average and
the second-prefix norm. The other includes log freezing, the moving
corner and the harmonic floor. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real

def harmonicPart (Y Z R : ℝ) := (Z-Y)*delta (Y/R)

def deltaCost (L : ℝ) := 7 * exp L * Real.sqrt 10 * Real.sqrt 2 / Real.sqrt L
def floorCost (L : ℝ) := 96 * (L+1) * exp ((H + 7/10) * L)

theorem harmonic_eq {K : Finset ℕ} {Q : ℕ} (h : K ⊆ Icc 1 Q)
    (N : ℕ) (L y z : ℝ) {D : ℝ} (hd : 0 < D) (ν : Column) :
    weight N Q ν (lam L K) (scalePair harmonicPart y z D) =
      -residual (Icc 1 Q) (Icc 1 Q) N L (z-y) (mask K) ν (fun B => y/((B:ℝ)*D)) := by
  rw [weight,lam,coeff_mask h,residual,neg_mul,neg_neg,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [scalePair,harmonicPart,scale_cancel _ _ (mem_Icc.mp hB).1 (mem_Icc.mp hq).1 hd,div_div,
    mul_comm D]
  ring

namespace Regime
variable {L y z D : ℝ} {K : Finset ℕ} {ν : Column} (h : Regime L y z D)
include h

theorem harmonic_paid (hk : K ⊆ Icc 1 (cutoff L H))
    (hv : harm (cutoff L β) ν ν ≤ 10) :
    |weight (cutoff L β) (cutoff L H) ν (lam L K) (scalePair harmonicPart y z D)| ≤
      deltaCost L := by
  have hu : 1 ∈ Icc 1 (cutoff L H) := mem_Icc.mpr
    ⟨le_rfl,cutoff_pos h.pos.le (by norm_num [H])⟩
  have hl := Pair.cutoff_log h.pos (u := β) (by norm_num [β]) (by norm_num [β])
  have hp : |(z-y)*mask K 1| ≤ exp L := by
    rw [abs_mul,abs_of_nonneg h.length]
    exact (mul_le_of_le_one_right h.length (mask_small _ _)).trans h.width
  rw [harmonic_eq hk _ _ _ _ h.d_pos,abs_neg]
  have hy : ∀ B ∈ Icc 1 (cutoff L β), 1 ≤ y/((B:ℝ)*D) := fun _ hB => h.y_lower hB
  have ht := h.large
  refine (residual_bound (covers_Icc _) hu (by linarith : 1 ≤ L) hl hy).trans ?_
  unfold deltaCost
  gcongr

theorem floor_paid (hk : K ⊆ Icc 1 (cutoff L H))
    (hv : harm (cutoff L β) ν ν ≤ 10) :
    |weight (cutoff L β) (cutoff L H) ν (lam L K) (scalePair residue y z D)| ≤
      floorCost L := by
  let N := cutoff L β
  let Q := cutoff L H
  have hl := Pair.cutoff_log h.pos (u := H) (by norm_num [H]) (by norm_num [H])
  have hu := Pair.cutoff_log h.pos (u := β) (by norm_num [β]) (by norm_num [β])
  have hm : (Q:ℝ) ≤ exp (H*L) := Nat.floor_le (exp_pos _).le
  have hp := h.pos
  let C := 8 * Real.sqrt (exp L)
  have hc : 0 ≤ C := by unfold C; positivity
  have he (B : ℕ) (hB : B ∈ Icc 1 N) :
      |∑ q ∈ Icc 1 Q, ν B * lam L K q * scalePair residue y z D B q| ≤ Q * (C*toll L y z D B) := by
    have hcard : #(Icc 1 Q) = Q := by simp [Nat.card_Icc]
    rw [← nsmul_eq_mul,← hcard,← sum_const,hcard]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    rw [abs_mul,abs_mul]
    have h0 : |lam L K q| ≤ 2 := coeff_le_two hk h.large hl (by simp) q
    have h1 := pointwise_second hv h.n_le hB
    have hw : |ν B| * |lam L K q| ≤ C :=
      (mul_le_mul h1 h0 (abs_nonneg _) (by positivity)).trans_eq (by unfold C; ring)
    exact mul_le_mul hw (h.residue_le (mem_Icc.mp hB).1 hq) (abs_nonneg _) hc
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum,← mul_sum]
  have hs := h.sum_toll N h.n_le hu
  calc
    _ ≤ (Q:ℝ) * (C * (12 * exp (L/5) * (L+1))) := by gcongr
    _ ≤ exp (H*L) * (C * (12 * exp (L/5) * (L+1))) := by gcongr
    _ = floorCost L := by
      unfold C floorCost
      rw [← exp_half,show (H+7/10)*L = H*L + (L/2+L/5) by ring,exp_add,exp_add]
      ring

end Regime
end PrimeGaps.Sharp
