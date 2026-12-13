import PrimeGaps07998.Unit
import PrimeGaps07998.Shell

/-! The unit against an actual whole column. Only the first power of
each prime in a squarefree index is needed in the favourable direction.
Higher powers are retained in the exact identity and charged with their sign. -/
noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

def whole (K : Finset ℕ) (L : ℝ) := sieve K L (fun _ => 1)
def massSum (K : Finset ℕ) (L : ℝ) := ∑ k ∈ K, mass L k
def density (B : Finset ℕ) (L : ℝ) : ℝ := ∑ n ∈ B, Λ n / n / L
def chargeAt (k : ℕ) (B : Finset ℕ) (L : ℝ) : ℝ :=
  ∑ n ∈ B, Λ n / n / L * (1 - localFactor n k)

theorem whole_one (K : Finset ℕ) (L : ℝ) : whole K L 1 = massSum K L := by
  simp [whole, sieve, massSum, local_one]

theorem weighted_whole (K B : Finset ℕ) (L : ℝ) :
    ∑ n ∈ B, Λ n / L * whole K L n / n =
      density B L * massSum K L - ∑ k ∈ K, mass L k * chargeAt k B L := by
  simp only [whole, sieve, mul_one, massSum, chargeAt, density, mul_sum, sum_div]
  rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by ring

theorem chargeAt_nonneg {k n : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    0 ≤ Λ n / n / L * (1 - localFactor n k) := by
  by_cases hzero : Λ n = 0
  · simp [hzero]
  obtain ⟨p,j,hp,hj,rfl⟩ :=
    (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hzero)
  refine mul_nonneg (div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Nat.cast_nonneg _)) hL.le) ?_
  rw [local_prime_pow hp hj.ne' hk.ne']
  split_ifs <;> simp

theorem chargeAt_first_powers {N k : ℕ} {L : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hkN : k ≤ N) (hs : Squarefree k) :
    scale L k ≤ chargeAt k (Icc 1 N) L := by
  have sub : k.primeFactors ⊆ Icc 1 N := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hp.one_le, (Nat.le_of_dvd hk hd).trans hkN⟩
  have eq : (∑ p ∈ k.primeFactors, Real.log p / L) = scale L k := by
    rw [← sum_div, ← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.mem_primeFactors.mp hp).1.ne_zero), ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hs]
    rfl
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => chargeAt_nonneg hk hL))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he := local_prime_pow hp (by decide : 1 ≠ (0 : ℕ)) hk.ne'
  rw [pow_one, ite_eq_left hd] at he
  rw [he, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_sub_cancel]
  have hpp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply le_of_eq
  field_simp

theorem firstMoment_le_charge {K : Finset ℕ} {N : ℕ} {L : ℝ} (hL : 0 < L)
    (hK : K ⊆ Icc 1 N) :
    firstMoment L K ≤ ∑ k ∈ K, mass L k * chargeAt k (Icc 1 N) L := by
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp (hK hk)
  by_cases hs : Squarefree k
  · exact mul_le_mul_of_nonneg_left (chargeAt_first_powers hL hk1 hk2 hs) (mass_nonneg hL.le _)
  simp [mass, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem density_cutoff {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    t - 2 / L ≤ density (Icc 1 (cutoff L t)) L ∧
      density (Icc 1 (cutoff L t)) L ≤ t + 7 / L := by
  obtain ⟨hl,hu⟩ := remainder_bounds (Real.one_le_exp (mul_nonneg ht hL.le))
  rw [remainder, Real.log_exp] at hl hu
  rw [density, ← sum_div, le_div_iff₀ hL, div_le_iff₀ hL, sub_mul, add_mul,
    div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']
  change t * L - 2 ≤ mangoldtSum _ ∧ mangoldtSum _ ≤ t * L + 7
  unfold cutoff
  constructor <;> linarith

theorem massSum_nonneg {L : ℝ} (hL : 0 < L) (K : Finset ℕ) :
    0 ≤ massSum K L := sum_nonneg fun _ _ => mass_nonneg hL.le _

theorem massSum_le_one {K : Finset ℕ} {L : ℝ} (hL : 10 ^ 9 ≤ L)
    (hK : K ⊆ Icc 1 (cutoff L H)) : massSum K L ≤ 1 := by
  have hl : 0 < L := by linarith
  refine (sum_le_sum_of_subset_of_nonneg hK (fun k _ _ => mass_nonneg hl.le k)).trans
    ((mass_prefix_upper hl (by norm_num [H] : 0 ≤ H)).trans ?_)
  have he : 37 / L ≤ 37 / (10 ^ 9) := by gcongr
  unfold H
  linarith

theorem unit_whole {K : Finset ℕ} {L : ℝ} (hL : 10 ^ 9 ≤ L)
    (hK : K ⊆ Icc 1 (cutoff L H)) :
    (1 - β) * massSum K L + firstMoment L K - 7 / L ≤
      cost (cutoff L β) L unitCol (whole K L) := by
  have hl : 0 < L := by linarith
  have ht : 0 ≤ β := by norm_num [β]
  have hs := hK.trans (Icc_subset_Icc_right (cutoff_mono hl.le (by norm_num [H,β] : H ≤ β)))
  rw [cost_unit (cutoff_pos hl.le ht), whole_one, weighted_whole]
  have he := mul_le_mul_of_nonneg_right (density_cutoff hl ht).2 (massSum_nonneg hl K)
  have hu := mul_le_mul_of_nonneg_left (massSum_le_one hL hK) (by positivity : 0 ≤ 7 / L)
  linarith only [he, hu, firstMoment_le_charge hl hs]

theorem prefix_moment {L : ℝ} (hL : 10 ^ 9 ≤ L) :
    v - 37 / L ≤ firstMoment L (Icc 1 (cutoff L b)) := by
  have hl : 0 < L := by linarith
  let K := Icc 1 (cutoff L b)
  let prefixSum := fun j : ℕ => ∑ k ∈ K, if k ≤ j then mass L k else 0
  have sub : K ⊆ Icc 1 (cutoff L H) :=
    Icc_subset_Icc_right (cutoff_mono hl.le (by norm_num [H,b,c,β] : b ≤ H))
  have hpre : ∀ j ∈ K, prefixSum j ≤ scale L j + 37 / L := by
    intro j hj
    have hj1 := (mem_Icc.mp hj).1
    have hsc : 0 ≤ scale L j := div_nonneg (Real.log_natCast_nonneg _) hl.le
    refine le_trans ?_ (mass_prefix_upper hl hsc)
    unfold prefixSum
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => mass_nonneg hl.le k)
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,
      (mem_filter.mp hk).2.trans ((le_cutoff hl hj1).mpr le_rfl)⟩
  have hsq : massSum K L * massSum K L ≤ 2 * ∑ j ∈ K, mass L j * prefixSum j := by
    let f := fun j k : ℕ => if k ≤ j then mass L j * mass L k else 0
    have eq : (∑ j ∈ K, mass L j * prefixSum j) = ∑ j ∈ K, ∑ k ∈ K, f j k := by
      simp [prefixSum, f, mul_sum]
    rw [eq, two_mul, massSum, sum_mul]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have hpos := mul_nonneg (mass_nonneg hl.le j) (mass_nonneg hl.le k)
    unfold f
    split_ifs <;> linarith
  have hle : (∑ j ∈ K, mass L j * prefixSum j) ≤
      firstMoment L K + massSum K L * (37 / L) := by
    rw [firstMoment, massSum, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun j hj => (mul_le_mul_of_nonneg_left (hpre j hj)
      (mass_nonneg hl.le _)).trans_eq (by ring)
  have hm : b ≤ massSum K L := mass_prefix_lower hl _
  have hb : 0 ≤ b := by norm_num [b,c,β]
  have hm2 := mul_self_le_mul_self hb hm
  have hlim := mul_le_mul_of_nonneg_right (massSum_le_one hL sub) (by positivity : 0 ≤ 37 / L)
  change v - 37 / L ≤ firstMoment L K
  unfold v
  linarith only [hsq,hle,hm2,hlim]

theorem unit_A {L : ℝ} (hL : 10 ^ 9 ≤ L) :
    (1 - β) * b + v - 44 / L ≤ cost (cutoff L β) L unitCol (whole (Icc 1 (cutoff L b)) L) := by
  have hl : 0 < L := by linarith
  have sub := Icc_subset_Icc_right (a := 1) (cutoff_mono hl.le (by norm_num [H,b,c,β] : b ≤ H))
  have h := mul_le_mul_of_nonneg_left (mass_prefix_lower hl b) (by norm_num [β] : 0 ≤ 1 - β)
  rw [show (44 : ℝ) / L = 37 / L + 7 / L by ring]
  have hu := unit_whole hL sub
  unfold massSum at hu
  linarith only [hu,h,prefix_moment hL]

end PrimeGaps
