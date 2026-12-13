import PrimeGaps07998.Allowances

/-! Count all auxiliary divisors at an actual integer hit before estimating a narrow edge. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {L c C Y Z : ℝ} {q Q : ℕ}

theorem multiples (hq : 0 < q) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if q ∣ n then (1:ℝ) else 0) = (↑(N/q):ℝ) := by
  rw [← sum_filter, sum_multiples_div hq N (fun _ => 1)]
  simp

theorem exact_hits (hq : 0 < q) (ho : Y ≤ Z) :
    hits (Y/q) (Z/q) = ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Z⌋₊, if q ∣ n then (1:ℝ) else 0 := by
  rw [hits,Nat.floor_div_natCast,Nat.floor_div_natCast,← sub_step _ _ (Nat.floor_mono ho),
    multiples hq,multiples hq]

theorem Ample.div_hits (h : Ample L c C) (ho : Y ≤ Z) (hz : 0 ≤ Z) (hu : Z ≤ p L 4) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, hits (Y/q) (Z/q)) ≤ B L * hits Y Z := by
  have he : (∑ q ∈ Icc 1 Q, hits (Y/q) (Z/q)) =
      ∑ q ∈ Icc 1 Q, ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Z⌋₊, if q ∣ n then (1:ℝ) else 0 :=
    sum_congr rfl fun _ hq => exact_hits (mem_Icc.mp hq).1 ho
  rw [he,sum_comm,hits_card ho,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (mem_Ioc.mp hn).1;omega
  have hn1 := (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans ((Nat.floor_le hz).trans hu)
  have hs : (Icc 1 Q).filter (· ∣ n) ⊆ n.divisors :=
    fun _ hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hn0⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (h.tau hn1)

theorem Ample.k_row (h : Ample L c C) (e : Fejer.Ends L Y Z)
    (hQ : (Q:ℝ) ≤ exp (2*L)) {k : ℕ} (hk : 1 ≤ k) :
    (∑ q ∈ Icc 1 Q, |kernel Y Z k q|) ≤ B L*hits (Y/k) (Z/k)+3*L*(exp L/k) := by
  have he : 0 ≤ Y := le_trans (by positivity) e.low
  have hz := he.trans e.order
  have hv : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk' := zero_lt_one.trans_le hv
  have hu : Z/k ≤ p L 4 := by
    refine (div_le_self hz hv).trans (e.high.trans ?_)
    rw [← pe L,ppow]
    push_cast
    have hl : 2 ≤ p L 2 := (by linarith [h.big] : (2:ℝ) ≤ B L).trans
      (h.small (by norm_num [δ,ρ,Grouping.α]))
    exact (mul_le_mul_of_nonneg_right hl (pos _ _).le).trans_eq (by rw [pmul];norm_num)
  have hd := h.div_hits (div_le_div_of_nonneg_right e.order hk'.le) (div_nonneg hz hk'.le) hu Q
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (hits (Y/k/q) (Z/k/q) + (q:ℝ)⁻¹ * (exp L/k)) := by
      refine sum_le_sum fun q _ => ?_
      rw [kernel,saw,← div_div,← div_div]
      have hh := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right e.order hk'.le)
        (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hits_nonneg hh),abs_of_nonneg (sub_nonneg.mpr hh),← sub_div,← sub_div,
        ← div_eq_inv_mul]
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right e.length hk'.le) (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      exact add_le_add hd (mul_le_mul_of_nonneg_right (harmSum_cap h.basic.big hQ) (by positivity))

end PrimeGaps.HB
