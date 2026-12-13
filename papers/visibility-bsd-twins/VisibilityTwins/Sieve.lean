module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite quadratic and counting steps in the upper sieve. The
arithmetic densities, the choice of weights and the remainder bound
are separate hypotheses. -/
namespace VisibilityTwins.Sieve
open Finset

variable {α β : Type*}

/-- Finite diagonalization. Take c r d = g(d) if r divides d and
zero otherwise, and w r = 1/h(r). -/
theorem diagonal (s : Finset α) (l w : α → ℝ) (c : α → α → ℝ) :
    (∑ d ∈ s, ∑ e ∈ s, l d * l e * (∑ r ∈ s, w r * c r d * c r e)) =
      ∑ r ∈ s, w r * (∑ d ∈ s, l d * c r d)^2 := by
  simp only [mul_sum]
  conv_lhs =>
    enter [2,d]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sq, sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  ring

theorem main_term (s : Finset α) (l h sign : α → ℝ) (c : α → α → ℝ)
    (h0 : ∀ r ∈ s, h r ≠ 0) (hm : ∀ r ∈ s, sign r ^ 2 = 1)
    (hL : ∀ r ∈ s, ∑ d ∈ s, l d * c r d = sign r * h r / (∑ i ∈ s, h i)) :
    (∑ d ∈ s, ∑ e ∈ s, l d * l e * (∑ r ∈ s, (h r)⁻¹ * c r d * c r e)) =
      1 / (∑ r ∈ s, h r) := by
  rw [diagonal]
  have he : ∀ r ∈ s, (h r)⁻¹ * (∑ d ∈ s, l d * c r d)^2 =
      h r / (∑ i ∈ s, h i)^2 := by
    intro r hr
    rw [hL r hr, div_pow, mul_pow, hm r hr]
    have := h0 r hr
    rw [← mul_div_assoc,one_mul,sq (h r), ← mul_assoc, inv_mul_cancel₀ this,one_mul]
  rw [sum_congr rfl he]
  simp only [div_eq_mul_inv, ← sum_mul]
  by_cases hn : ∑ i ∈ s, h i = 0
  · simp [hn]
  field_simp

/-- S is the whole sector, T the sifted points. The signed residual
matrix is kept in the output before taking absolute values. -/
theorem upper (S T : Finset β) (s : Finset α) (l : α → ℝ) (a : β → α → ℝ)
    (model err : α → α → ℝ) (mass price : ℝ)
    (sub : T ⊆ S) (hs : ∀ x ∈ T, ∑ d ∈ s, l d * a x d = 1)
    (he : ∀ d ∈ s, ∀ e ∈ s, (∑ x ∈ S, a x d * a x e) = mass * model d e + err d e)
    (hm : (∑ d ∈ s, ∑ e ∈ s, l d * l e * model d e) = price) :
    (T.card : ℝ) ≤ mass * price + ∑ d ∈ s, ∑ e ∈ s, l d * l e * err d e := by
  calc
    (T.card : ℝ) = ∑ x ∈ T, (∑ d ∈ s, l d * a x d)^2 := by
      rw [sum_congr (g := fun _ => (1:ℝ)) rfl (fun x hx => by rw [hs x hx, one_pow])]
      simp
    _ ≤ ∑ x ∈ S, (∑ d ∈ s, l d * a x d)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ d ∈ s, ∑ e ∈ s, l d * l e * (∑ x ∈ S, a x d * a x e) := by
      simp only [sq,sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [← hm]
      conv_rhs => simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he'
      rw [he d hd e he']
      ring

end VisibilityTwins.Sieve
