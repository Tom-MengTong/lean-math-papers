import OrderTest
open Finset FourSelmer.Flip
noncomputable section
namespace FourSelmer.TestLaw
variable {A : Type} [Fintype A]

def observed (m : ℕ) (a : A → ℝ) (r k : A → ℕ) (j : ℕ) :=
  ∑ i, if r i+j = 2*m ∧ k i=j then a i else 0

def expected (m : ℕ) (a : A → ℝ) (r : A → ℕ) (j : ℕ) :=
  ∑ i, if r i+j = 2*m then a i else 0

def linearTest (m : ℕ) (u : ℕ → ℝ) (f : ℕ → ℂ) :=
  ∑ j ∈ range (2*m+1), (u j : ℂ)*f j

lemma empirical (m : ℕ) (a : A → ℝ) (r k : A → ℕ) (f : ℕ → ℂ) :
    (∑ i, (a i:ℂ)*orderTest m f (r i) (2^(k i))) =
    linearTest m (observed m a r k) f := by
  simp_rw [test_order_value, mul_sum]
  rw [sum_comm]
  unfold linearTest observed
  apply sum_congr rfl
  intro j _
  rw [Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma predicted (m : ℕ) (a : A → ℝ) (r : A → ℕ) (f : ℕ → ℂ) :
    (∑ i, (a i:ℂ)*model (r i) (orderTest m f (r i))) =
    linearTest m (slice m (expected m a r)) f := by
  simp_rw [test_order_model,mul_sum]
  rw [sum_comm]
  unfold linearTest slice expected
  apply sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul,Complex.ofReal_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [mul_assoc]

def phase (d : ℝ) : ℂ := if 0 ≤ d then 1 else -1

theorem sign_test (m : ℕ) (p u : ℕ → ℝ) :
    ‖linearTest m p (fun j => phase (p j-u j)) -
      linearTest m u (fun j => phase (p j-u j))‖ =
    ∑ j ∈ range (2*m+1), |p j-u j| := by
  unfold linearTest
  rw [←sum_sub_distrib]
  have h (j : ℕ) : (p j:ℂ)*phase (p j-u j) - (u j:ℂ)*phase (p j-u j) =
      (↑|p j-u j|:ℂ) := by
    unfold phase
    split
    · rename_i hj
      simp [abs_of_nonneg hj]
    · rename_i hj
      simp [abs_of_neg (lt_of_not_ge hj)]
      ring
  simp_rw [h]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
#print axioms empirical
#print axioms predicted
#print axioms sign_test
end FourSelmer.TestLaw
