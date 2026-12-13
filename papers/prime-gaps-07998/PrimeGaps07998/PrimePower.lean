import PrimeGaps07998.UnitCore

/-! Cost of all prime powers on a moving cell of the unit row.
For a fixed p the relevant prime powers divide the greatest power
not exceeding the outer cutoff. The full sum of their Λ weights
is at most log N. We allow all k prime factors in the last bound. -/
noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

theorem mangoldt_multiples {N p : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    {B : Finset ℕ} (hB : B ⊆ Icc 1 N) :
    (∑ n ∈ B with p ∣ n, Λ n) ≤ Real.log N := by
  let t := p ^ Nat.log p N
  have ht : 0 < t := pow_pos hp.pos _
  have hsub : ((B.filter (p ∣ ·)).filter (fun n => Λ n ≠ 0)) ⊆ t.divisors := by
    intro n hn
    obtain ⟨hn,hz⟩ := mem_filter.mp hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨r,j,hr,hj,rfl⟩ := (isPrimePow_nat_iff _).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz)
    have he := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
    subst r
    exact Nat.mem_divisors.mpr
      ⟨Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (mem_Icc.mp (hB hn)).2),ht.ne'⟩
  have le : (t : ℝ) ≤ N := by exact_mod_cast Nat.pow_log_le_self p (Nat.ne_of_gt hN)
  refine le_trans ?_ (Real.log_le_log (by exact_mod_cast ht : (0 : ℝ) < t) le)
  rw [← ArithmeticFunction.vonMangoldt_sum]
  have he : (∑ n ∈ B with p ∣ n, Λ n) =
      ∑ n ∈ (B.filter (p ∣ ·)).filter (fun n => Λ n ≠ 0), Λ n := by
    symm
    refine sum_subset (filter_subset _ _) fun n hm hh => ?_
    exact by_contra fun h => hh (mem_filter.mpr ⟨hm,h⟩)
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem chargeAt_eq {k : ℕ} (hk : 0 < k) (B : Finset ℕ) (L : ℝ) :
    chargeAt k B L = ∑ p ∈ k.primeFactors, ∑ n ∈ B with p ∣ n,
      Λ n / n / L * p := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : Λ n = 0
  · simp [hn]
  obtain ⟨p,j,hp,hj,rfl⟩ :=
    (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  rw [local_prime_pow hp hj.ne' hk.ne']
  have hq : ∀ q ∈ k.primeFactors, q ≠ p → ¬q ∣ p ^ j := by
    intro q hq hn hd
    have h := (Nat.mem_primeFactors.mp hq).1
    exact hn ((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow hd))
  by_cases hd : p ∣ k
  · rw [sum_eq_single_of_mem p (Nat.mem_primeFactors.mpr ⟨hp,hd,hk.ne'⟩)
      (fun q h hne => ite_eq_right (hq q h hne)), ite_eq_left hd, sub_sub_cancel,
      ite_eq_left (dvd_pow_self _ hj.ne')]
  · rw [ite_eq_right hd, sub_self, mul_zero]
    symm
    exact sum_eq_zero fun q h => ite_eq_right
      (hq q h fun e => hd (e ▸ (Nat.mem_primeFactors.mp h).2.1))

theorem power_ratio {L : ℝ} (hL : 0 < L) :
    Real.exp (H * L) * (Real.exp (H * L) / Real.exp (c * L)) ≤ 3 / L := by
  have hz := Real.add_one_le_exp ((c - 2 * H) * L)
  have h : L ≤ 3 * Real.exp ((c - 2 * H) * L) := by
    norm_num [c,H] at hz ⊢
    linarith only [hz, hL]
  have eq : Real.exp (H * L) * (Real.exp (H * L) / Real.exp (c * L)) =
      1 / Real.exp ((c - 2 * H) * L) := by
    rw [← mul_div_assoc, ← Real.exp_add, ← Real.exp_sub, one_div, ← Real.exp_neg]
    congr 1
    ring
  rw [eq, div_le_div_iff₀ (Real.exp_pos _) hL, one_mul]
  exact h

theorem chargeAt_moving {L y z : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (hz : z ≤ b)
    {k : ℕ} (hk : k ∈ Icc 1 (cutoff L H)) :
    chargeAt k (band L (c + y) (c + z)) L ≤ 3 / L := by
  let B := band L (c + y) (c + z)
  have sub : B ⊆ Icc 1 (cutoff L β) := fun n hn =>
    mem_Icc.mpr ⟨((mem_band hL).mp hn).1,
      (mem_Ioc.mp hn).2.trans (cutoff_mono hL.le (by unfold b at hz; linarith))⟩
  have subk : k.primeFactors ⊆ Icc 1 (cutoff L H) := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hp.one_le,(Nat.le_of_dvd (mem_Icc.mp hk).1 hd).trans (mem_Icc.mp hk).2⟩
  have hβ : 0 ≤ β := by norm_num [β]
  have hN := cutoff_pos hL.le hβ
  have hN' : Real.log ↑(cutoff L β) ≤ L := by
    have h := (le_cutoff hL hN).mp (le_refl (cutoff L β))
    rw [scale, div_le_iff₀ hL] at h
    exact h.trans (mul_le_of_le_one_left hL.le (by norm_num [β]))
  have h0 : (cutoff L H : ℝ) ≤ Real.exp (H * L) := Nat.floor_le (Real.exp_pos _).le
  rw [chargeAt_eq (mem_Icc.mp hk).1]
  calc
    _ ≤ ∑ _p ∈ k.primeFactors, (Real.exp (H * L) / Real.exp (c * L)) := by
      refine sum_le_sum fun p hp => ?_
      have h := (Nat.mem_primeFactors.mp hp).1
      have hp' : (p : ℝ) ≤ Real.exp (H * L) := le_trans
        (by exact_mod_cast (mem_Icc.mp (subk hp)).2) h0
      calc
        _ ≤ ∑ n ∈ B with p ∣ n, (Λ n / L) * (Real.exp (H * L) / Real.exp (c * L)) := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hn,hg,_⟩ := (mem_band hL).mp (mem_filter.mp hn).1
          have hx : Real.exp (c * L) ≤ n := by
            rw [← Real.le_log_iff_exp_le (by exact_mod_cast hn : (0 : ℝ) < n),
              ← le_div_iff₀ hL]
            exact (le_add_of_nonneg_right hy).trans hg.le
          rw [show Λ n / (n : ℝ) / L * p = Λ n / L * ((p : ℝ) / n) by ring]
          exact mul_le_mul_of_nonneg_left
            (by gcongr)
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le)
        _ ≤ _ := by
          rw [← sum_mul, ← sum_div]
          apply mul_le_of_le_one_left (by positivity)
          exact (div_le_one hL).mpr ((mangoldt_multiples h hN sub).trans hN')
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (power_ratio hL)
      have hc := card_le_card subk
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact le_trans (by exact_mod_cast hc) h0

end PrimeGaps
