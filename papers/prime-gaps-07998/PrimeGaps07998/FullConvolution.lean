import PrimeGaps07998.TailReduction

/-! For an actual second prefix, complete the Λ slot before estimating
any oscillatory sum. Completion at the exact inner cutoff is reversed
by a separate sum. There is no such completion for the unit column. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
open scoped ArithmeticFunction
variable {L s : ℝ} {A N k a : ℕ} {K : Finset ℕ} {ν : Column}

theorem packed_prefix (hk : 0 < k) (hs : cutoff L s ≤ N)
    (hf : ∀ B ∈ Icc 1 N, ν B = pref L s K B) :
    packed N ν k = ∑ v ∈ k.divisors,
      Λ v * pref L s K (k/v) := by
  have hd : (Icc 1 N).filter (· ∣ k) ⊆ k.divisors :=
    fun B hB => Nat.mem_divisors.mpr ⟨(mem_filter.mp hB).2,hk.ne'⟩
  rw [packed_eq]
  calc
    _ = ∑ B ∈ (Icc 1 N).filter (· ∣ k), pref L s K B * Λ (k/B) :=
      sum_congr rfl fun B hB => by rw [hf B (mem_filter.mp hB).1]
    _ = ∑ B ∈ k.divisors, pref L s K B * Λ (k/B) := by
      refine sum_subset hd fun B hB hh => ?_
      have h : ¬ B ≤ cutoff L s := fun ht => hh (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hB,ht.trans hs⟩,(Nat.mem_divisors.mp hB).1⟩)
      rw [pref,ite_eq_right h,zero_mul]
    _ = _ := by
      rw [← Nat.sum_div_divisors k (fun B => pref L s K B * Λ (k/B))]
      refine sum_congr rfl fun v hv => ?_
      rw [Nat.div_div_self (Nat.mem_divisors.mp hv).1 hk.ne',mul_comm]

theorem mangoldt_subsum (hk : 0 < k) (a : ℕ) :
    (∑ v ∈ k.divisors with a ∣ k/v, Λ v) =
      if a ∣ k then log (k/a:ℕ) else 0 := by
  split
  next h =>
    have ha : 0 < k/a := Nat.div_pos (Nat.le_of_dvd hk h) (Nat.pos_of_dvd_of_pos h hk)
    have he : k.divisors.filter (fun v => a ∣ k/v) = (k/a).divisors := by
      ext v
      rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hv,_⟩,hd⟩
        refine ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_,ha.ne'⟩
        rw [mul_comm];exact Nat.mul_dvd_of_dvd_div hv hd
      · rintro ⟨hv,_⟩
        have hd := hv.trans (Nat.div_dvd_of_dvd h)
        refine ⟨⟨hd,hk.ne'⟩,(Nat.dvd_div_iff_mul_dvd hd).mpr ?_⟩
        rw [mul_comm];exact Nat.mul_dvd_of_dvd_div h hv
    rw [he,ArithmeticFunction.vonMangoldt_sum]
  next h =>
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact (h (hv'.trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hv).1))).elim

def completions (A : ℕ) (l : Column) (k : ℕ) :=
  ∑ a ∈ Icc 1 A, if a ∣ k then l a * log (k/a:ℕ) else 0

theorem free_completion (hk : 0 < k) (hc : Covers K (Icc 1 A)) (L : ℝ) :
    (∑ v ∈ k.divisors, Λ v * whole K L (k/v)) = completions A (lam L K) k := by
  simp only [whole,sieve_expansion hc,mul_sum,mul_ite,mul_zero]
  rw [sum_comm,completions]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,← sum_mul,mangoldt_subsum hk]
  simp only [ite_mul,zero_mul,lam,mul_comm]

def missing (A D V : ℕ) (l : Column) (k : ℕ) :=
  ∑ a ∈ Icc 1 A, ∑ v ∈ Icc 1 V,
    if v*a ∣ k ∧ D*v < k then l a * Λ v else 0

theorem strict_cut {v D : ℕ} (hk : 0 < k) (hv : v ∣ k) :
    D < k/v ↔ D*v < k := by
  have hp := Nat.pos_of_dvd_of_pos hv hk
  rw [← Nat.mul_lt_mul_right hp,Nat.div_mul_cancel hv]

end PrimeGaps.Sharp
