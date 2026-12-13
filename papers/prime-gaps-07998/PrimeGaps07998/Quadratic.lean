import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The exact quadratic cost before passage to asymptotics

We sum over targets n and divisors q of n. The weight Λ(q) accounts for
each prime power, including higher powers. There is no squarefree
restriction on the members n of a column.
-/

noncomputable section
open Finset
open scoped ArithmeticFunction

namespace PrimeGaps

abbrev Column := ℕ → ℝ

/-- The harmonic form with the integer part of the physical cutoff D. -/
def harm (N : ℕ) (f g : Column) : ℝ :=
  ∑ n ∈ Icc 1 N, f n * g n / (n : ℝ)

/-- The oriented shift, with L = log M. Source n / q and target n are distinct
when the coefficient is nonzero. -/
def shift (N : ℕ) (L : ℝ) (f g : Column) : ℝ :=
  ∑ n ∈ Icc 1 N, ∑ q ∈ n.divisors, Λ q / L * f (n / q) * g n / (n : ℝ)

/-- Q from CROSS, with both orientations retained. -/
def cost (N : ℕ) (L : ℝ) (f g : Column) : ℝ :=
  harm N f g - shift N L f g - shift N L g f

namespace cost
variable (N : ℕ) (L : ℝ) (f g h : Column)

theorem symm : cost N L f g = cost N L g f := by
  have hr : harm N f g = harm N g f := by
    unfold harm
    exact sum_congr rfl fun n _ => by rw [mul_comm (f n)]
  unfold cost
  rw [hr]
  ring

theorem add_left : cost N L (f + g) h = cost N L f h + cost N L g h := by
  simp only [cost, harm, shift, Pi.add_apply, add_mul, mul_add, add_div, sum_add_distrib]
  ring

theorem add_right : cost N L h (f + g) = cost N L h f + cost N L h g := by
  rw [symm, add_left, symm N L f h, symm N L g h]

theorem smul_left (t : ℝ) : cost N L (t • f) h = t * cost N L f h := by
  have h1 : harm N (t • f) h = t * harm N f h := by
    simp only [harm, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun n _ => by ring
  have h2 : shift N L (t • f) h = t * shift N L f h := by
    simp only [shift, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun n _ => sum_congr rfl fun q _ => by ring
  have h3 : shift N L h (t • f) = t * shift N L h f := by
    simp only [shift, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun n _ => sum_congr rfl fun q _ => by ring
  simp only [cost, h1, h2, h3]
  ring

theorem smul_right (t : ℝ) : cost N L h (t • f) = t * cost N L h f := by
  rw [symm, smul_left, symm]

theorem sub_left : cost N L (f - g) h = cost N L f h - cost N L g h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, add_left, smul_left]
  ring

theorem sub_right : cost N L h (f - g) = cost N L h f - cost N L h g := by
  rw [symm, sub_left, symm N L f h, symm N L g h]

end cost

/-- The exact edge energy. No asymptotic replacement has been made. -/
def edge (N : ℕ) (L : ℝ) (f g : Column) : ℝ :=
  ∑ n ∈ Icc 1 N, ∑ q ∈ n.divisors,
    Λ q / L * (f (n / q) - f n) * (g (n / q) - g n) / (n : ℝ)

def sourceDiag (N : ℕ) (L : ℝ) (f g : Column) : ℝ :=
  ∑ n ∈ Icc 1 N, ∑ q ∈ n.divisors,
    Λ q / L * f (n / q) * g (n / q) / (n : ℝ)

def targetDiag (N : ℕ) (L : ℝ) (f g : Column) : ℝ :=
  ∑ n ∈ Icc 1 N, Real.log n / L * f n * g n / (n : ℝ)

/-- The reverse diagonal is exactly log n, even for prime powers. -/
theorem edge_identity (N : ℕ) (L : ℝ) (f g : Column) :
    cost N L f g = edge N L f g + harm N f g -
      sourceDiag N L f g - targetDiag N L f g := by
  have diag : targetDiag N L f g =
      ∑ n ∈ Icc 1 N, ∑ q ∈ n.divisors, Λ q / L * f n * g n / (n : ℝ) := by
    unfold targetDiag
    exact sum_congr rfl fun n _ => by
      rw [← ArithmeticFunction.vonMangoldt_sum]
      simp only [div_eq_mul_inv, sum_mul]
  rw [diag]
  unfold cost harm shift edge sourceDiag
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h := sum_congr (s₁ := n.divisors) (s₂ := n.divisors) rfl
    (f := fun q => Λ q / L * (f (n / q) - f n) * (g (n / q) - g n) / (n : ℝ))
    (g := fun q => Λ q / L * f (n / q) * g (n / q) / (n : ℝ) -
      Λ q / L * f (n / q) * g n / (n : ℝ) - Λ q / L * g (n / q) * f n / (n : ℝ) +
      Λ q / L * f n * g n / (n : ℝ)) (fun q _ => by ring)
  rw [h]
  simp only [sum_add_distrib, sum_sub_distrib]
  ring

end PrimeGaps
