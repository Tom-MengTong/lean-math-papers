import PrimeGaps07998.SawBlock
import PrimeGaps07998.JumpPrice
import PrimeGaps07998.SmallDivisors

/-! Absorb all jump terms and the logarithmic number of frequency blocks.
Here M = exp L and the common truncation is floor(P / M^c). -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Real Ratios

variable {L P X U c δ : ℝ} {J : ℕ}

theorem log_bounds (hl : 1 ≤ L) (hj : 0 < J) (hJ : (J:ℝ) ≤ exp (2*L)) :
    1+log J ≤ 3*L ∧ (Nat.log 2 J:ℝ)+1 ≤ 5*L ∧ √(1+log (2*J)) ≤ 2*L := by
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hj0 : (0:ℝ) < J := zero_lt_one.trans_le hj'
  have hh : log J ≤ 2*L := by simpa using log_le_log hj0 hJ
  refine ⟨by linarith,?_,?_⟩
  · have hp : (2:ℝ)^Nat.log 2 J ≤ J := by exact_mod_cast Nat.pow_log_le_self 2 hj.ne'
    have ht := log_le_log (by positivity) hp
    rw [log_pow] at ht
    have hl2 : 1/2 ≤ log 2 := by
      convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
      norm_num
    linarith [mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 J))]
  · rw [sqrt_le_left (by positivity),log_mul (by norm_num) hj0.ne']
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem spectral_le (hl : 1 ≤ L) (hj : 0 < J) (hJ : (J:ℝ) ≤ exp (2*L)) (U : ℝ) :
    spectral J (exp L) U ≤ 320000*L^2*(exp L/U^2) := by
  obtain ⟨_,hh,hh'⟩ := log_bounds hl hj hJ
  unfold spectral
  refine (mul_le_mul hh (mul_le_mul_of_nonneg_left hh' (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  ring

theorem span_charge (hl : 4 ≤ L) (hp : 1 ≤ P) (hu : P ≤ exp ((5/4)*L))
    (hd : 0 < δ) (k : ℤ) (hk : k ∈ span P) :
    (k.toNat.divisors.card:ℝ) ≤ SmallDiv.C δ * exp (δ * (2*L)) := by
  obtain ⟨hk₁,hk₂⟩ := mem_span.mp hk
  have hk' : 0 < k := by exact_mod_cast zero_lt_one.trans_le (hp.trans hk₁)
  apply SmallDiv.exp_bound hd
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hk'.le]
  calc
    _ ≤ 4 * exp ((5/4)*L) := by linarith
    _ ≤ exp ((3/4)*L) * exp ((5/4)*L) := by
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((3/4)*L)]) (exp_pos _).le
    _ = _ := by rw [← exp_add];ring_nf

theorem range_gates (hl : 1 ≤ L) (hp : 1 ≤ P) (hu : P ≤ exp ((5/4)*L))
    (hc : 0.98 ≤ c) (hw : exp (c*L) ≤ P) :
    (0 < ⌊P/exp (c*L)⌋₊ ∧ (⌊P/exp (c*L)⌋₊:ℝ) ≤ exp (2*L)) ∧
    (exp L)^2 ≤ exp (c*L)^3 ∧ P^3 ≤ exp (c*L)^2 * exp L^2 := by
  have h0 := zero_le_one.trans hl
  obtain ⟨hj,_,hu'⟩ := cut_bounds (exp_pos _) hw
  refine ⟨⟨hj,hu'.trans ?_⟩,?_,?_⟩
  · rw [div_le_iff₀ (exp_pos _),← exp_add]
    exact hu.trans (exp_le_exp.mpr (by nlinarith))
  · rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hc h0,h0]
  · refine (pow_le_pow_left₀ (zero_le_one.trans hp) hu 3).trans ?_
    rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hc h0,h0]

theorem endpoint_price (hl : 1 ≤ L) (hp : 1 ≤ P) (hu : P ≤ exp ((5/4)*L))
    (hc : 0.98 ≤ c) (hw : exp (c*L) ≤ P)
    (hx : exp L^2/2 ≤ X) (hx' : X ≤ 2*exp L^2) :
    cost ⌊P/exp (c*L)⌋₊ P X ≤ 4800000 * L * exp (c*L) := by
  obtain ⟨⟨hj,hJ⟩,h₂,h₃⟩ := range_gates hl hp hu hc hw
  refine (cut_cost (exp_pos _) (exp_pos _) hw hx hx' h₂ h₃).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_bounds hl hj hJ).1 (by norm_num : (0:ℝ) ≤ 1600000)) (exp_pos (c*L)).le).trans_eq ?_
  ring

end PrimeGaps.Fejer
