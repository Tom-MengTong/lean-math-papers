import PrimeGaps07998.HarmonicNorm
import PrimeGaps07998.Unit

/-!
# ARITHMETIC (1a) on its original scale

The class below is larger than the allowed class of *second* prefixes.
Only the residual, not the other error terms of (1), is bounded here.
-/
noncomputable section
namespace PrimeGaps
open Finset Filter

def SecondPrefix (L : ℝ) (ν : Column) : Prop :=
  ν = unitCol ∨ ∃ (K : Finset ℕ) (g : Column),
    K ⊆ Icc 1 (cutoff L 1) ∧ (∀ k ∈ K, |g k| ≤ 1) ∧ ν = sieve K L g

theorem SecondPrefix.norm {N : ℕ} {L : ℝ} {ν : Column} (hν : SecondPrefix L ν)
    (hL : 100 ≤ L) (hn : N ≤ cutoff L 1) : harm N ν ν ≤ 10 := by
  have hl : 0 < L := by linarith
  have hot := cutoff_pos hl.le (show (0:ℝ) ≤ 1 by norm_num)
  have he : Real.log (cutoff L 1) ≤ L := by
    have h := (le_cutoff hl hot).mp le_rfl
    rwa [scale,div_le_iff₀ hl,one_mul] at h
  have sub : harm N ν ν ≤ harm (cutoff L 1) ν ν :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn)
      fun n _ _ => div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  refine sub.trans ?_
  rcases hν with rfl|⟨K,g,hk,hg,rfl⟩
  · rw [unit_harm hot]; norm_num [unitCol]
  · exact sieve_harm_bound hL he hk hg

theorem physical_lower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ x D : ℝ, a * Real.exp (2*L) ≤ x → 0 < D →
      D ≤ Real.exp (β*L) → ∀ B ∈ Icc 1 (cutoff L β), 1 ≤ x / ((B:ℝ)*D) := by
  have hc : 0 < 2-2*β := by norm_num [β]
  filter_upwards [eventually_ge_atTop (-Real.log a / (2-2*β))] with L hL
  intro x D hx hd hu B hb
  have hp : 0 < (B : ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
  have hm : (B : ℝ) ≤ Real.exp (β*L) :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp hb).2
  rw [le_div_iff₀ (mul_pos hp hd),one_mul]
  refine (mul_le_mul hm hu hd.le (Real.exp_pos _).le).trans (le_trans ?_ hx)
  have hi := (div_le_iff₀ hc).mp hL
  conv_rhs => lhs; rw [← Real.exp_log ha]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

/-- Uniform in both real truncations, with a fixed lower comparison a
for x/M². There is no harmonic-norm hypothesis on the second column. -/
theorem physical_residual {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (K Q : Finset ℕ) (N : ℕ) (x D h : ℝ) (f ν : Column),
      Covers K Q → 1 ∈ K → |f 1| ≤ 1 → SecondPrefix L ν →
      N ≤ cutoff L β → a * Real.exp (2*L) ≤ x → 0 < D → D ≤ Real.exp (β*L) →
      0 ≤ h → h ≤ C * Real.exp L →
      |residual K Q N L h f ν (fun B => x / ((B:ℝ)*D))| ≤
        7 * (C * Real.exp L) * Real.sqrt 10 * Real.sqrt 2 / Real.sqrt L := by
  filter_upwards [physical_lower ha,eventually_ge_atTop (100:ℝ)] with L hlow hL
  intro K Q N x D h f ν hc hu hf hν hn hx hd he h0 hh
  have hl : 0 < L := by linarith
  have hN : N ≤ cutoff L 1 := hn.trans (cutoff_mono hl.le (by norm_num [β]))
  have ht : Real.log N ≤ L := by
    by_cases hn0 : N = 0
    · simpa [hn0] using hl.le
    have h' := (le_cutoff hl (Nat.pos_of_ne_zero hn0)).mp hN
    rwa [scale,div_le_iff₀ hl,one_mul] at h'
  have hy : ∀ B ∈ Icc 1 N, 1 ≤ x / ((B:ℝ)*D) :=
    fun B hb => hlow x D hx hd he B (Icc_subset_Icc_right hn hb)
  have hmul : |h * f 1| ≤ C * Real.exp L := by
    rw [abs_mul,abs_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 hf).trans hh
  refine (residual_bound hc hu (by linarith : 1 ≤ L) ht hy).trans ?_
  have hn' := hν.norm hL hN
  gcongr

end PrimeGaps
