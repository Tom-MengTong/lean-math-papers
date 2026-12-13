import PrimeGaps07998.PrefixSpan
import PrimeGaps07998.PrefixError
import PrimeGaps07998.Coefficient
import PrimeGaps07998.InnerA

/-! The actual support of each truncated prefix, including the shell whose
unit coefficient cancels. The second prefix only incurs its harmonic norm. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Mesh

theorem Tag.bounds {L t : ℝ} {K : Finset ℕ} (h : Tag L t K) :
    4/5 ≤ t ∧ t ≤ β := by
  cases h with
  | old hy ht hl => exact ⟨by unfold c at ht; linarith,hl⟩
  | wideRow hy _ ht hl => exact ⟨by unfold c at ht; linarith,hl⟩
  | shell => exact ⟨by norm_num [β],le_rfl⟩

theorem Tag.support {L t : ℝ} {K : Finset ℕ} (h : Tag L t K) (hl : 0 ≤ L) :
    K ⊆ Icc 1 (cutoff L H) := by
  cases h with
  | old hy ht hu =>
    apply Icc_subset_Icc_right (cutoff_mono hl _)
    unfold β at hu
    unfold c at ht
    unfold H
    linarith
  | wideRow hy hu ht hl' =>
    apply Icc_subset_Icc_right (cutoff_mono hl _)
    unfold wide H
    linarith
  | shell => exact filter_subset _ _

theorem atom_harm {L : ℝ} {ν : Column} (hl : 100 ≤ L)
    (hv : Atom L ν ∨ ν = unitCol) : harm (cutoff L β) ν ν ≤ 10 := by
  have hp : 0 < L := by linarith
  have hn := cutoff_mono hp.le (show β ≤ 1 by norm_num [β])
  rcases hv with ⟨t,K,hk,hf⟩|rfl
  · have hu : SecondPrefix L (whole K L) := by
      refine Or.inr ⟨K,fun _ => 1,?_,by simp,rfl⟩
      exact (hk.support hp.le).trans (Icc_subset_Icc_right
        (cutoff_mono hp.le (show H ≤ 1 by norm_num [H])))
    refine le_trans ?_ (hu.norm hl hn)
    refine sum_le_sum fun B hB => ?_
    rw [hf B hB,pref]
    split
    · exact le_rfl
    · rw [zero_mul,zero_div]
      exact div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  · exact SecondPrefix.norm (Or.inl rfl) hl hn

def mask (K : Finset ℕ) : Column := fun k => if k ∈ K then 1 else 0

theorem mask_small (K : Finset ℕ) (k : ℕ) : |mask K k| ≤ 1 := by
  unfold mask
  split <;> norm_num

theorem coeff_mask {K D : Finset ℕ} (h : K ⊆ D) (L : ℝ) :
    coeff K L (fun _ => 1) = coeff D L (mask K) := by
  ext q
  rw [coeff,coeff,← sum_subset h (f := fun k =>
    if q ∈ k.divisors then mass L k * mask K k * (ArithmeticFunction.moebius q : ℝ) * q else 0)
    (by intro k hk h'; simp [mask,h'])]
  exact sum_congr rfl fun k hk => by simp [mask,hk]

theorem pointwise_second {N : ℕ} {ν : Column} (hv : harm N ν ν ≤ 10)
    {M : ℝ} (hn : N ≤ M) {B : ℕ} (hB : B ∈ Icc 1 N) :
    |ν B| ≤ 4 * Real.sqrt M := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast (mem_Icc.mp hB).1
  have hbn : (B:ℝ) ≤ M := (Nat.cast_le.mpr (mem_Icc.mp hB).2).trans hn
  have hh : ν B * ν B / B ≤ 10 := by
    refine le_trans ?_ hv
    exact single_le_sum (f := fun b : ℕ => ν b * ν b / b)
      (fun b _ => div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)) hB
  have hp := hb.trans_le hbn
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hp.le]
  nlinarith [(div_le_iff₀ hb).mp hh]

end PrimeGaps.Sharp
