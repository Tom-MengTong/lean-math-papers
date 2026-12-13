import PrimeGaps07998.EdgeShift

/-! All higher powers, summed with their original Λ weight. The geometric
series is finite. No uniform estimate for one exponent is summed infinitely. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset LocalMass Radical
open scoped ArithmeticFunction

theorem geometric_power {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ j ∈ ids N, Λ (p^(j+1)) / (↑(p^(j+1)) : ℝ) ≤ charge p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hx := sub_pos.mpr h
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  let tail := fun j : ℕ => Real.log p / ((p:ℝ)^(j+1) * (p-1))
  have he : (∑ j ∈ ids N, Λ (p^(j+1)) / (↑(p^(j+1)) : ℝ)) + tail N =
      Real.log p / ((p:ℝ) * (p-1)) := by
    induction N with
    | zero => simp [ids,tail]
    | succ n hn =>
      rw [ids,sum_Icc_succ_top (by omega : 1 ≤ n+1),add_assoc]
      have ht : Λ (p^(n+1+1)) / (↑(p^(n+1+1)):ℝ) + tail (n+1) = tail n := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow]
        unfold tail
        rw [pow_succ (p:ℝ) (n+1)]
        field_simp
        ring
      rw [ht]
      exact hn
  have hh : 0 ≤ tail N :=
    div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  refine ((le_add_of_nonneg_right hh).trans he.le).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem nonprime_weight (N : ℕ) :
    ∑ q ∈ ids N with ¬q.Prime, Λ q / q ≤ 36 := by
  let R := (ids N).filter fun q => ¬q.Prime
  let D := (low N) ×ˢ ids N
  let key : ℕ × ℕ → ℕ := fun t => t.1^(t.2+1)
  have hn : ∀ n : ℕ, 0 ≤ Λ n / n := fun _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have he : (∑ q ∈ R, Λ q / q) = ∑ q ∈ R with Λ q ≠ 0, Λ q / q := by
    symm
    refine sum_subset (filter_subset _ _) fun q hq hd => ?_
    have hz : Λ q = 0 := by_contra fun h => hd (mem_filter.mpr ⟨hq,h⟩)
    rw [hz,zero_div]
  have hs : R.filter (fun q => Λ q ≠ 0) ⊆ D.image key := by
    intro q hq
    obtain ⟨hq,hz⟩ := mem_filter.mp hq
    obtain ⟨hq,hnot⟩ := mem_filter.mp hq
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz)
    obtain ⟨ha,hb⟩ := mem_Icc.mp hq
    have hj' : j ≠ 1 := by rintro rfl; exact hnot (by simpa using hp)
    have hp' : p ≤ N := (Nat.le_of_dvd ha (dvd_pow_self _ hj.ne')).trans hb
    have hj'' : j ≤ N :=
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le j)).trans hb
    refine mem_image.mpr ⟨(p,j-1),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hp'⟩,hp⟩
    · exact mem_Icc.mpr ⟨by omega,by omega⟩
    · simp [key,Nat.sub_add_cancel hj]
  refine he.le.trans ((sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hn q)).trans ?_)
  refine (sum_image_le_of_nonneg (fun q _ => hn q)).trans ?_
  rw [sum_product]
  exact (sum_le_sum fun _ hp => geometric_power (base_primes N _ hp) N).trans
    (charge_sum (base_primes N))

theorem linkWeight_nonneg {L : ℝ} (hL : 0 ≤ L) (q : ℕ) : 0 ≤ linkWeight L q :=
  div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) hL

theorem prime_edge {N K : ℕ} {L : ℝ} (hL : 100 ≤ L) (hK : K ≤ N)
    (hN : N ≤ cutoff L 1) {f g : Column} (hf : Small K f) (hg : Small K g) :
    |edge N L (R K L f) (R K L g) -
      ∑ p ∈ low K, linkWeight L p * link N p (R K L f) (R K L g)| ≤ 360/L := by
  let F := fun q => linkWeight L q * link N q (R K L f) (R K L g)
  have hs : low K ⊆ low N := filter_subset_filter _ (Icc_subset_Icc_right hK)
  have he : ∑ p ∈ low K, F p = ∑ p ∈ low N, F p := by
    refine sum_subset hs fun p hp hm => ?_
    have ht := base_primes _ _ hp
    have h : K < p := lt_of_not_ge fun h =>
      hm (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.one_le,h⟩,ht⟩)
    simp [F,prime_link ht,jump_zero h,harm]
  have ee : edge N L (R K L f) (R K L g) - ∑ p ∈ low K, F p =
      ∑ q ∈ ids N with ¬q.Prime, F q := by
    rw [he,rearrange,sub_eq_iff_eq_add,add_comm]
    exact (sum_filter_add_sum_filter_not (ids N) Nat.Prime F).symm
  have hl : 0 < L := by linarith
  rw [ee]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ ids N with ¬q.Prime, linkWeight L q * 10 := by
      refine sum_le_sum fun q _ => ?_
      by_cases hz : Λ q = 0
      · simp [F,linkWeight,hz]
      obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz)
      unfold F
      rw [abs_mul,abs_of_nonneg (linkWeight_nonneg hl.le _),
        power_link hp hj.ne']
      exact mul_le_mul_of_nonneg_left (prefixes hL ((Nat.div_le_self _ _).trans hN)
        (hK.trans hN) (small_jump hp.pos hf) (small_jump hp.pos hg)) (linkWeight_nonneg hl.le _)
    _ ≤ _ := by
      rw [← sum_mul]
      unfold linkWeight
      simp only [← sum_div]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith only [nonprime_weight N]) hl.le

end PrimeGaps.Pair
