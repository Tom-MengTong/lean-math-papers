import PrimeGaps07998.Sources

/-! Use the true seventh-order identity against an arbitrary functional. One factor 2 per subtraction, and at most fourteen slots, suffice. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Truncated
open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {L c C t y z : ℝ} {T m n : ℕ} {a b : AF}

def test (T : ℕ) (g : ℕ → ℝ) : AF →+ ℝ where
  toFun a := ∑ k ∈ Icc 1 T, a k * g k
  map_zero' := by simp
  map_add' a b := by
    change (∑ k ∈ Icc 1 T, (a k+b k)*g k) = _
    simp only [add_mul,sum_add_distrib]

def accounts (L : ℝ) (T : ℕ) (F : AF →+ ℝ) :=
  ∀ a : AF, Represents L T 14 a → |F a| ≤ tuplePrice L

variable {F : AF →+ ℝ}

theorem accounts.step (u : accounts L T F) (h : Ample L c C) (ht : (T:ℝ) ≤ p L 2)
    (i : ℕ) (w : Represents L T m a) (hi : m+2*i ≤ 14) :
    |F (Truncated.B (cutoff L (1/5)) ^ i * a)| ≤ 2^i * tuplePrice L := by
  induction i generalizing m a with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact u _ (w.relax (by omega))
  | succ i ih =>
    let K := cutoff L (1/5)
    have hh : Truncated.B K ^ (i+1) * a =
        Truncated.B K ^ i * a -
        Truncated.B K ^ i * (Truncated.A K * ((ArithmeticFunction.zeta : AF) * a)) := by
      rw [pow_succ,mul_assoc]
      conv_lhs => rhs;rw [Truncated.B,sub_mul,one_mul,mul_assoc]
      rw [mul_sub]
    rw [hh,map_sub]
    have h₁ := ih w (by omega)
    have h₂ := ih ((mu_letter h T).prepend ((zeta_letter h ht).prepend w)) (by omega)
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem accounts.seven (u : accounts L T F) (h : Ample L c C) (hL : 2*L ≤ HB.B L)
    (ht : (T:ℝ) ≤ p L 2) :
    |F (expansion (cutoff L (1/5)) 7)| ≤ 127 * tuplePrice L := by
  let K := cutoff L (1/5)
  have hw := (mu_letter h T).prepend (log_letter hL ht).seed
  have he : expansion K 7 =
      ∑ i ∈ range 7, Truncated.B K ^ i * (Truncated.A K * ArithmeticFunction.log) := by
    rw [expansion,mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_comm (Truncated.A K),mul_assoc]
  rw [he,map_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
    u.step h ht i hw (by have := mem_range.mp hi;omega)).trans_eq ?_)
  rw [← sum_mul]
  norm_num [sum_range_succ]

def SevenAt (L : ℝ) := ∀ k : ℕ, k ≤ 2 * p L 1.2 → expansion (cutoff L (1/5)) 7 k = Λ k

theorem accounts.mangoldt (h : Ample L c C) (hL : 2*L ≤ HB.B L) (h₇ : SevenAt L)
    (be : Regime L y z (exp (t*L))) {g : ℕ → ℝ}
    (u : accounts L (top L t y) (test (top L t y) g)) :
    |test (top L t y) g Λ| ≤ 127 * tuplePrice L := by
  have he : test (top L t y) g Λ = test (top L t y) g (expansion (cutoff L (1/5)) 7) :=
    sum_congr rfl fun i hi => congrArg (· * g i)
      (h₇ i ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (top_plain be))).symm
  rw [he]
  exact u.seven h hL (top_bound h be)

end PrimeGaps.HB
