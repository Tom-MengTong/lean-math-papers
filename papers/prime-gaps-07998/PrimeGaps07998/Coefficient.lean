import PrimeGaps07998.HarmonicNorm

/-!
# A uniform bound for every divisor coefficient

Removing the last prime of q charges a *disjoint* part of the shorter
mass. Iterating costs exactly q. This proves the coefficient bound for
arbitrary submasks of the index prefix, without counting a repeated divisor.
-/
noncomputable section
open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace PrimeGaps

def divisibleMass (N : ℕ) (L : ℝ) (q : ℕ) := ∑ k ∈ Icc 1 N with q ∣ k, mass L k

theorem remove_last {p r : ℕ} (hp : p.Prime) (hr : r.Coprime p) (N : ℕ) {L : ℝ}
    (hL : 0 ≤ L) :
    (p : ℝ) * divisibleMass N L (r*p) ≤ divisibleMass N L r := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  let g := fun k => if r ∣ k then (if p ∣ k then 0 else mass L k) else 0
  have he : divisibleMass N L (r*p) =
      ∑ n ∈ Icc 1 N with p ∣ n, if r*p ∣ n then mass L n else 0 := by
    rw [divisibleMass,sum_filter,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hd : r*p ∣ n
    · simp [hd,dvd_trans (dvd_mul_left p r) hd]
    · simp [hd]
  have he' : ((p:ℝ)-1) * divisibleMass N L (r*p) = ∑ n ∈ Icc 1 (N/p), g n := by
    rw [he,sum_multiples_div hp.pos,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_dvd_mul_iff_right hp.ne_zero]
    by_cases hk : p ∣ k
    · simp [g,hk,mass_repeat hp hk]
    · simp only [g,ite_eq_right hk,mass_mul_prime hp hk]
      split
      · exact mul_div_cancel₀ _ (sub_pos.mpr h).ne'
      · exact mul_zero _
  have hg : (∑ k ∈ Icc 1 N, g k) = divisibleMass N L r - divisibleMass N L (r*p) := by
    simp only [divisibleMass,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hi : r*p ∣ k ↔ r ∣ k ∧ p ∣ k :=
      ⟨fun he => ⟨(dvd_mul_right _ _).trans he,(dvd_mul_left _ _).trans he⟩,
       fun he => hr.mul_dvd_of_dvd_of_dvd he.1 he.2⟩
    by_cases hm : r ∣ k <;> by_cases hn : p ∣ k <;> simp [hi,g,hm,hn]
  have hu : ∑ n ∈ Icc 1 (N/p), g n ≤ ∑ n ∈ Icc 1 N, g n := by
    refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _)) ?_
    intro k _ _
    unfold g
    split_ifs <;> first | exact mass_nonneg hL _ | exact le_rfl
  rw [← he',hg] at hu
  linarith only [hu]

theorem divisible_bound {q : ℕ} (hq : Squarefree q) (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (q:ℝ) * divisibleMass N L q ≤ ∑ k ∈ Icc 1 N, mass L k := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · simp [hq1,divisibleMass]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq1
    obtain ⟨r,hr⟩ := hd
    rw [mul_comm] at hr
    have hs : Squarefree (r*p) := hr ▸ hq
    have hpos : 0 < r := Nat.pos_of_ne_zero fun h => hq.ne_zero (by simp [hr,h])
    have ht : r < q := by rw [hr]; exact lt_mul_of_one_lt_right hpos hp.one_lt
    have hu := ih r ht (hs.squarefree_of_dvd (dvd_mul_right _ _))
    rw [hr,Nat.cast_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (remove_last hp (Nat.coprime_of_squarefree_mul hs) N hL)
      (Nat.cast_nonneg _)).trans hu

theorem coeff_bound {K : Finset ℕ} {N : ℕ} {L : ℝ} (hk : K ⊆ Icc 1 N)
    (hl : 0 ≤ L) {f : Column} (hf : ∀ k ∈ K, |f k| ≤ 1) (q : ℕ) :
    |coeff K L f q| ≤ ∑ k ∈ Icc 1 N, mass L k := by
  by_cases hq : Squarefree q
  · have hmu : |(μ q : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq
    refine le_trans ?_ (divisible_bound hq N hl)
    rw [coeff,← sum_filter,divisibleMass,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have sub : K.filter (fun k => q ∈ k.divisors) ⊆ (Icc 1 N).filter (fun k => q ∣ k) := by
      intro k hh
      exact mem_filter.mpr ⟨hk (mem_filter.mp hh).1,(Nat.mem_divisors.mp (mem_filter.mp hh).2).1⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg q) (mass_nonneg hl k)) :
        (∑ k ∈ K with q ∈ k.divisors, (q:ℝ) * mass L k) ≤ _)
    refine sum_le_sum fun k hh => ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (mass_nonneg hl _),hmu,mul_one,
      abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),mul_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mass_nonneg hl _) (hf k (mem_filter.mp hh).1)) (Nat.cast_nonneg _)
  · simp only [coeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq,Int.cast_zero,
      mul_zero,zero_mul,ite_self,sum_const_zero,abs_zero]
    exact sum_nonneg fun _ _ => mass_nonneg hl _

theorem coeff_le_two {K : Finset ℕ} {N : ℕ} {L : ℝ} (hk : K ⊆ Icc 1 N)
    (hb : 100 ≤ L) (hl : Real.log N ≤ L) {f : Column} (hf : ∀ k ∈ K, |f k| ≤ 1) (q : ℕ) :
    |coeff K L f q| ≤ 2 :=
  (coeff_bound hk (by linarith) hf q).trans (mass_total_le_two hb hl)

end PrimeGaps
