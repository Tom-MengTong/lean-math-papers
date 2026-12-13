import PrimeGaps07998.FullConvolution

/-! The strict complement D < B is never discarded. Since v divides k,
the usable v range is 1 ≤ v ≤ floor(T/(D+1)). -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
open scoped ArithmeticFunction
variable {L s : ℝ} {A N D T k : ℕ} {K : Finset ℕ} {ν : Column}

theorem missing_set (hk : 0 < k) (ht : k ≤ T) (a D : ℕ) :
    (k.divisors.filter (fun v => D < k/v)).filter (fun v => a ∣ k/v) =
    (Icc 1 (T/(D+1))).filter (fun v => v*a ∣ k ∧ D*v < k) := by
  ext v
  rw [mem_filter,mem_filter,Nat.mem_divisors,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hv,_⟩,hd⟩,ha⟩
    have hp := Nat.pos_of_dvd_of_pos hv hk
    refine ⟨⟨hp,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,Nat.mul_dvd_of_dvd_div hv ha,
      (strict_cut hk hv).mp hd⟩
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le hp).mp (show D+1 ≤ k/v from hd)).trans ht
  · rintro ⟨_,ha,hd⟩
    have hv : v ∣ k := (dvd_mul_right v a).trans ha
    exact ⟨⟨⟨hv,hk.ne'⟩,(strict_cut hk hv).mpr hd⟩,(Nat.dvd_div_iff_mul_dvd hv).mpr ha⟩

theorem missing_eq (hk : 0 < k) (ht : k ≤ T) (hc : Covers K (Icc 1 A)) (L : ℝ) (D : ℕ) :
    (∑ v ∈ k.divisors with D < k/v, Λ v * whole K L (k/v)) =
    missing A D (T/(D+1)) (lam L K) k := by
  simp only [whole,sieve_expansion hc,mul_sum,mul_ite,mul_zero]
  rw [sum_comm,missing]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,← sum_filter,missing_set hk ht]
  refine sum_congr rfl fun v _ => ?_
  exact mul_comm _ _

theorem packed_exact (hk : 0 < k) (ht : k ≤ T) (hc : Covers K (Icc 1 A))
    (hs : cutoff L s ≤ N) (hf : ∀ B ∈ Icc 1 N, ν B = pref L s K B) :
    packed N ν k = completions A (lam L K) k -
      missing A (cutoff L s) (T/(cutoff L s+1)) (lam L K) k := by
  rw [packed_prefix hk hs hf, ← free_completion hk hc, ← missing_eq hk ht hc,sum_filter,
    ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [pref]
  split_ifs <;> first | omega | ring

theorem packed_unit (k : ℕ) (hn : 1 ≤ N) : packed N unitCol k = Λ k := by
  rw [packed,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hn⟩)]
  · simp [unitCol]
  · intro B _ hb
    simp [unitCol,hb]

end PrimeGaps.Sharp
