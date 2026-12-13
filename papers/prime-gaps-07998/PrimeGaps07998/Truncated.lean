import PrimeGaps07998.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact finite factor decomposition used before grouping

Use the genuine Dirichlet convolution, with the ordered antidiagonal
at each multiplication. The bound on v is imposed on the product after
convolution. No primality or squarefreeness condition is imposed on v.
-/
noncomputable section
open Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace PrimeGaps.Truncated

abbrev AF := ArithmeticFunction ℝ

def A (K : ℕ) : AF :=
  ⟨fun n => if n ≤ K then (μ n : ℝ) else 0,by simp⟩

def B (K : ℕ) : AF := 1 - A K * (ArithmeticFunction.zeta : AF)

theorem A_apply (K n : ℕ) : A K n = if n ≤ K then (μ n : ℝ) else 0 := rfl

theorem B_support {K n : ℕ} (h : n < K+1) : B K n = 0 := by
  change (1 : AF) n - (A K * (ArithmeticFunction.zeta : AF)) n = 0
  rw [ArithmeticFunction.one_apply, ArithmeticFunction.coe_mul_zeta_apply]
  apply sub_eq_zero.mpr
  rw [← sum_mu_divisors]
  refine sum_congr rfl fun d hd => ?_
  have he := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  rw [A_apply,ite_eq_left (by omega)]

def Starts (f : AF) (a : ℕ) : Prop := ∀ n < a, f n = 0

theorem Starts.mul {a b : ℕ} {f g : AF} (hf : Starts f a) (hg : Starts g b) :
    Starts (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hw
  by_cases h : w.1 < a
  · rw [hf _ h,zero_mul]
  have ht : w.2 < b := by
    by_contra! h'
    exact hn.not_ge ((Nat.mul_le_mul (le_of_not_gt h) h').trans_eq he)
  rw [hg _ ht,mul_zero]

theorem starts_one (f : AF) : Starts f 1 := by
  intro n hn
  rw [Nat.lt_one_iff.mp hn,ArithmeticFunction.map_zero]

theorem B_power (K r : ℕ) : Starts ((B K)^r) ((K+1)^r) := by
  induction r with
  | zero => simp only [pow_zero]; exact starts_one _
  | succ r ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul fun _ h => B_support h

theorem mu_A (K : ℕ) : (μ : AF) * (1 - B K) = A K := by
  rw [B,sub_sub_cancel,mul_comm (A K),← mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,
    one_mul]

def expansion (K r : ℕ) : AF :=
  A K * (∑ i ∈ range r, (B K)^i) * ArithmeticFunction.log

theorem exact_error (K r : ℕ) : expansion K r = Λ - (B K)^r * Λ := by
  unfold expansion
  rw [← mu_A K,mul_assoc (μ : AF),mul_comm (1 - B K),geom_sum_mul_neg, mul_right_comm,
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, mul_sub, mul_one, mul_comm Λ]

theorem exact_below {K r v : ℕ} (hv : v < (K+1)^r) : expansion K r v = Λ v := by
  have he := (B_power K r).mul (starts_one Λ) v (by simpa only [mul_one] using hv)
  rw [exact_error]
  change Λ v - ((B K)^r * Λ) v = Λ v
  rw [he, sub_zero]

theorem seven (C : ℝ) : ∀ᶠ L : ℝ in atTop,
    ∀ v : ℕ, v ≤ C * Real.exp (1.2 * L) → expansion (cutoff L (1/5)) 7 v = Λ v := by
  have hf := Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (show (0:ℝ) < 1/5 by norm_num))
  filter_upwards [hf.eventually (eventually_gt_atTop C)] with L hL
  change C < Real.exp (L*(1/5)) at hL
  intro v hv
  apply exact_below
  have hi : Real.exp ((1/5)*L) < (cutoff L (1/5) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have he : (v : ℝ) < ((cutoff L (1/5) : ℝ) + 1)^7 := by
    calc
      _ < Real.exp (L*(1/5)) * Real.exp (1.2 * L) :=
        hv.trans_lt (mul_lt_mul_of_pos_right hL (Real.exp_pos _))
      _ = (Real.exp ((1/5)*L))^7 := by rw [← Real.exp_add,← Real.exp_nat_mul]; norm_num; ring_nf
      _ < _ := pow_lt_pow_left₀ hi (Real.exp_pos _).le (by decide)
  exact_mod_cast he

end PrimeGaps.Truncated
