import PrimeGaps07998.Chord
import PrimeGaps07998.Bend

/-! Convexity after lifting both signs by the same quadratic. -/
noncomputable section
open Set
namespace PrimeGaps.Quad

variable {f : ℝ → ℝ} {M : ℝ}

theorem Bend.convex (h : Bend f M) :
    ConvexOn ℝ univ (fun x => f x + M/2*x^2) := by
  obtain ⟨g,k,h⟩ := h
  have hp : ∀ x, HasDerivAt (fun t : ℝ => M/2*t^2) (M*x) x := by
    intro x
    convert ((hasDerivAt_id' x).fun_pow 2).const_mul (M/2) using 1
    norm_num
    ring
  have hq : ∀ x, HasDerivAt (fun t : ℝ => M*t) M x := fun x => by
    simpa using (hasDerivAt_id' x).const_mul M
  have h1 := fun x => (h x).1.fun_add (hp x)
  have h2 := fun x => (h x).2.1.fun_add (hq x)
  have hd : deriv (fun x => f x + M/2*x^2) = fun x => g x + M*x :=
    funext fun x => (h1 x).deriv
  refine convexOn_univ_of_deriv2_nonneg (fun x => (h1 x).differentiableAt) ?_ ?_
  · rw [hd]
    exact fun x => (h2 x).differentiableAt
  · intro x
    rw [Function.iterate_succ_apply',Function.iterate_one,hd,(h2 x).deriv]
    linarith [(abs_le.mp (h x).2.2).1]

theorem Bend.lifted (h : Bend f M) : Lifted f M := by
  have hn : Bend (fun x => - f x) M := by simpa using h.scale (-1)
  have he : (fun x => |f x| + M/2*x^2) =
      ((fun x => f x + M/2*x^2) ⊔ (fun x => -f x + M/2*x^2)) := by
    ext x
    simp only [Pi.sup_apply,abs_eq_max_neg,max_add_add_right]
  unfold Lifted
  rw [he]
  exact h.convex.sup hn.convex

end PrimeGaps.Quad
