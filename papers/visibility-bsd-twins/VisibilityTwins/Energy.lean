module

public import VisibilityTwins.Sieve

@[expose] public section

/-! Two elementary inequalities for the analytic appendix. The first
bounds the energy from below by the reciprocal of a support bound.
The second regroups nonzero steps with their full multiplicities. -/
namespace VisibilityTwins.Energy
open Finset

theorem mass_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a)^2 ≤ (s.card : ℝ) * (∑ a ∈ s, (f a)^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

/-- A probability law supported on the sums of three progressions. -/
theorem triple {α : Type*} [AddCommGroup α] [DecidableEq α]
    (s t u : Finset α) (f : α → ℝ) (a b c : α → α)
    (mass : ∑ x ∈ ((s ×ˢ (t ×ˢ u)).image (fun y => a y.1 + b y.2.1 + c y.2.2)), f x = 1) :
    1 ≤ (s.card:ℝ) * t.card * u.card *
      ∑ x ∈ ((s ×ˢ (t ×ˢ u)).image (fun y => a y.1 + b y.2.1 + c y.2.2)), f x ^ 2 := by
  have h := mass_sq ((s ×ˢ (t ×ˢ u)).image (fun y => a y.1 + b y.2.1 + c y.2.2)) f
  rw [mass,one_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← card_product,← card_product]
  exact Nat.cast_le.mpr card_image_le

variable {α β : Type*} [DecidableEq β]

/-- The complete multiplicity of a step. -/
def mult (s : Finset α) (step : α → β) (r : β) : ℕ :=
  (s.filter (fun a => step a = r)).card

theorem regroup (s : Finset α) (t : Finset β) (step : α → β)
    (h : ∀ a ∈ s, step a ∈ t) (b : β → ℝ) :
    (∑ a ∈ s, b (step a)) = ∑ r ∈ t, (mult s step r:ℝ) * b r := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun r _ => ?_
  have he : ∀ a ∈ s.filter (fun a => step a = r), b (step a) = b r :=
    fun a ha => congrArg b (mem_filter.mp ha).2
  rw [sum_congr (g := fun _ => b r) rfl he]
  simp [mult]

/-- Type I. The step second moment is paid once, with no equidistribution
of steps assumed. -/
theorem step_energy (s : Finset α) (t : Finset β) (step : α → β)
    (h : ∀ a ∈ s, step a ∈ t) (b : β → ℝ) :
    (∑ a ∈ s, b (step a))^2 ≤
      (∑ r ∈ t, (mult s step r:ℝ)^2) * (∑ r ∈ t, (b r)^2) := by
  rw [regroup s t step h]
  exact sum_mul_sq_le_sq_mul_sq t _ _

end VisibilityTwins.Energy
