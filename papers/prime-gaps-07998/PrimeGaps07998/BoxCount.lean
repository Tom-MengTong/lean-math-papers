import PrimeGaps07998.PowerBoxes

/-! The only prime distribution assumption for the outer wings is a
count in translates of the interval of length exactly √y. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology

def B : ℝ := 36/11
theorem B_pos : 0 < B := by norm_num [B]

def PrimeBoxes : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℝ in atTop,
    ∀ S : Finset ℕ, (∀ n ∈ S, Box y n) → (∀ n ∈ S, n.Prime) →
      (S.card : ℝ) ≤ (B+δ) * Real.sqrt y / Real.log y

theorem box_weight {y : ℝ} (hy : 2 ≤ y) (S : Finset ℕ) (hs : ∀ n ∈ S, Box y n) :
    ∑ n ∈ S, wt n ≤ S.card * ((Real.log y + Real.log 2)/Real.sqrt y) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n hn => ?_
  exact div_le_div₀
    (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
    (vonMangoldt_le_log.trans (box_log hy (hs n hn)))
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (hs n hn).1.le)

theorem high_weight {y : ℝ} (hy : 2 ≤ y) (S : Finset ℕ) (hs : ∀ n ∈ S, Box y n)
    (ht : ∀ n ∈ S, ¬ n.Prime) :
    ∑ n ∈ S, wt n ≤ 8 * ((Real.log y)^2 / Real.sqrt y) := by
  classical
  let R := S.filter fun n => wt n ≠ 0
  have hr (n) (hn : n ∈ R) : n ∈ S := (mem_filter.mp hn).1
  have hh : (R.card : ℝ) ≤ 4 * Real.log y := by
    refine high_count hy R (fun n hn => hs n (hr n hn)) (fun n hn => ht n (hr n hn)) ?_
    intro n hn hz
    exact (mem_filter.mp hn).2 (by simp [wt,hz])
  have hl := Real.log_le_log (by norm_num) hy
  have hp : 0 < Real.log y := Real.log_pos (by linarith)
  rw [← Finset.sum_filter_ne_zero]
  refine (box_weight hy R (fun n hn => hs n (hr n hn))).trans ?_
  have h2 : (Real.log y+Real.log 2)/Real.sqrt y ≤ 2*Real.log y/Real.sqrt y :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  refine ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg R.card)).trans
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*Real.log y/Real.sqrt y))).trans_eq ?_
  ring

theorem high_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ S : Finset ℕ, (∀ n ∈ S, Box y n) →
      (∀ n ∈ S, ¬ n.Prime) → ∑ n ∈ S, wt n ≤ δ := by
  have h : Tendsto (fun y : ℝ => 8 * ((Real.log y)^2 / Real.sqrt y)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.const_mul 8)
  filter_upwards [eventually_ge_atTop 2,h.eventually_le_const hd] with y hy hc S hs ht
  exact (high_weight hy S hs ht).trans hc

theorem primes_weighted (hB : PrimeBoxes) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ S : Finset ℕ, (∀ n ∈ S, Box y n) → (∀ n ∈ S, n.Prime) →
      ∑ n ∈ S, wt n ≤ B + δ := by
  let A := B+δ/2
  have h : Tendsto (fun y : ℝ => A*(1+Real.log 2/Real.log y)) atTop (𝓝 A) := by
    have hh := (tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop
    simpa using (hh.const_add 1).const_mul A
  have ha : A < B+δ := by unfold A; linarith
  filter_upwards [eventually_ge_atTop 2,h.eventually_le_const ha,hB _ (half_pos hd)]
    with y hy hc hm S hs ht
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  refine (box_weight hy S hs).trans ((mul_le_mul_of_nonneg_right (hm S hs ht) (by positivity :
    0 ≤ (Real.log y+Real.log 2)/Real.sqrt y)).trans (le_trans (le_of_eq ?_) hc))
  unfold A
  field_simp

end PrimeGaps.Wings
