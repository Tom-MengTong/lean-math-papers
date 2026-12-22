import PeriodGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The row label can depend arbitrarily on the sampled point.
Cauchy is applied before enlargement to a whole interval. -/
open Finset
namespace FourSelmer.Period
noncomputable section
variable {P T D : Finset ℕ} {N : ℕ} {B C δ : ℝ}

def sample (P D : Finset ℕ) (a : ℕ) (t : ℕ → ℕ) (α : ℕ → ℂ) (F : ℕ → Tests) :=
  ∑ i ∈ P, α i * total D (F (t i)) (a+i)

theorem enlarge (hP : P ⊆ range N) (a : ℕ) (t : ℕ → ℕ) (ht : ∀ i ∈ P, t i ∈ T)
    (F : ℕ → Tests) :
    ∑ i ∈ P, ‖total D (F (t i)) (a+i)‖^2 ≤ ∑ j ∈ T, energy D (F j) a N := by
  unfold energy
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hP
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun i hi => single_le_sum (f:=fun j => ‖total D (F j) (a+i)‖^2)
    (fun _ _ => sq_nonneg _) (ht i hi)

theorem cauchy (hP : P ⊆ range N) (a : ℕ) (t : ℕ → ℕ) (ht : ∀ i ∈ P, t i ∈ T)
    (α : ℕ → ℂ) (ha : ∀ i ∈ P, ‖α i‖ ≤ 1)
    (F : ℕ → Tests) (H : ∀ j ∈ T, Controlled D (F j) B C)
    (hs : ∀ d ∈ D, ((collisions D d).card:ℝ) ≤ δ*D.card) :
    ‖sample P D a t α F‖^2 ≤
      (P.card:ℝ) * (T.card * ((D.card:ℝ)^2 * B^2 * (C^2+N*δ))) := by
  have hh : ‖sample P D a t α F‖ ≤ ∑ i ∈ P, ‖total D (F (t i)) (a+i)‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  have hx := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ))
    (fun i => ‖total D (F (t i)) (a+i)‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left ((enlarge hP a t ht F).trans ?_) (Nat.cast_nonneg _))
  exact (sum_le_sum fun j hj => second_moment (H j hj) hs a N).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem average (hP : P ⊆ range N) (hp : 0 < P.card) (hd : 0 < D.card) (a : ℕ)
    (t : ℕ → ℕ) (ht : ∀ i ∈ P, t i ∈ T) (α : ℕ → ℂ) (ha : ∀ i ∈ P, ‖α i‖ ≤ 1)
    (F : ℕ → Tests) (H : ∀ j ∈ T, Controlled D (F j) B C)
    (hs : ∀ d ∈ D, ((collisions D d).card:ℝ) ≤ δ*D.card) :
    (‖sample P D a t α F‖ / ((P.card:ℝ)*D.card))^2 ≤
      T.card * B^2 * (C^2 + N*δ) / (P.card:ℝ) := by
  rw [div_pow,div_le_iff₀ (by positivity)]
  refine (cauchy hP a t ht α ha F H hs).trans_eq ?_
  have hp' : 0 < (P.card:ℝ) := by positivity
  field_simp

#print axioms cauchy
#print axioms average
end
end FourSelmer.Period
