import PrimeGaps07998.SignedFloors
import PrimeGaps07998.UniformRectangle
import PrimeGaps07998.Subpower

/-! Uniform column bounds at the actual cutoff. Nothing is assumed about
an atom outside [1,M^β]. The exponent in the divisor bound is fixed before L. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real

variable {L t y z D : ℝ} {ν : Column} {K : Finset ℕ}

def tax : ℝ := 1/10^8
def slack : ℝ := 1/10^7
def columnLimit (L : ℝ) := 2 * SmallDiv.C tax * exp (tax*L)

theorem column_pos (L : ℝ) : 0 < columnLimit L :=
  mul_pos (mul_pos (by norm_num) (SmallDiv.C_pos (by norm_num [tax]))) (exp_pos _)

theorem lam_limit (hl : 100 ≤ L) (h : Tag L t K) (q : ℕ) :
    |lam L K q| ≤ 2 := by
  have hp : 0 < L := by linarith
  exact coeff_le_two (h.support hp.le) hl (Pair.cutoff_log hp
    (by norm_num [H]) (by norm_num [H])) (by simp) _

theorem atom_limit (hl : 100 ≤ L) (h : Atom L ν ∨ ν = unitCol) {n : ℕ}
    (hn : n ∈ Icc 1 (cutoff L β)) : |ν n| ≤ 2 * n.divisors.card := by
  have hp : 0 ≤ L := by linarith
  have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1
  rcases h with ⟨t,K,ht,he⟩|rfl
  · rw [he n hn,pref]
    split
    · have hc : Covers K (Icc 1 (cutoff L H)) :=
        fun i hi => covers_Icc _ _ (ht.support hp hi)
      rw [whole,sieve_expansion hc,← sum_filter]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hs : (Icc 1 (cutoff L H)).filter (· ∣ n) ⊆ n.divisors :=
        fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hn'⟩
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
      refine (sum_le_sum (s:=n.divisors) (fun q _ => lam_limit hl ht q)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]
    · rw [abs_zero];positivity
  · rw [unitCol]
    split
    next he => subst n;norm_num
    next => rw [abs_zero];positivity

theorem atom_small (hl : 100 ≤ L) (h : Atom L ν ∨ ν = unitCol) {n : ℕ}
    (hn : n ∈ Icc 1 (cutoff L β)) : |ν n| ≤ columnLimit L := by
  have he : (n:ℝ) ≤ exp L :=
    ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp hn).2).trans
      (exp_le_exp.mpr (mul_le_of_le_one_left (by linarith) (by norm_num [β])))
  refine (atom_limit hl h hn).trans ?_
  rw [columnLimit,mul_assoc]
  exact mul_le_mul_of_nonneg_left (SmallDiv.exp_bound (by norm_num [tax]) he) (by norm_num)

def kernel (y z : ℝ) (n r : ℕ) := saw (y/(n*r)) (z/(n*r))

def shortForm (L y z : ℝ) (w v : Column) :=
  weight (cutoff L β) (cutoff L H) w v (kernel y z)

theorem Regime.ends (h : Regime L y z D) : Fejer.Ends L y z :=
  ⟨by linarith [h.large],h.low,h.ord,h.high,h.width⟩

theorem short_bound (h : Fejer.Ends L y z) {w v : Column} {B C : ℝ}
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hw : ∀ n ∈ Icc 1 (cutoff L β), |w n| ≤ B)
    (hv : ∀ r ∈ Icc 1 (cutoff L H), |v r| ≤ C) :
    |shortForm L y z w v| ≤ C*B*Fejer.rectanglePrice L slack := by
  have hl : 0 ≤ L := by linarith [h.large]
  have hs := Fejer.logarithmic_size (x:=β) (y:=H) (u:=slack) hl (by norm_num [slack])
    (by norm_num [slack,β]) (by norm_num [slack,β,H])
  have hh := Fejer.uniform_rectangle (N:=cutoff L β) (Q:=cutoff L H)
    (W:=fun n => (w n:ℂ)) (V:=fun r => (v r:ℂ)) h (by norm_num [slack]) hs
    (Nat.floor_le (exp_pos _).le) (Nat.floor_le (exp_pos _).le)
    (one_le_exp_iff.mpr (mul_nonneg (by norm_num [β]) hl))
    (one_le_exp_iff.mpr (mul_nonneg (by norm_num [H]) hl)) hc hb
    (fun r hr => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hv r hr)
    (fun n hn => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw n hn)
  simpa only [shortForm,weight,kernel,Fejer.rectangle,Fejer.each,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using hh

end PrimeGaps.Sharp
