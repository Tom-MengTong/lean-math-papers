import GrowthCost
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The contribution of the incomplete periods can be absorbed into
the exponent from pairs of twists with a common prime. -/
open Real
namespace FourSelmer.Period
noncomputable section

theorem period_cost {h X C : ℝ} (hh : 1 ≤ h) (hx : 0 < X)
    (hl : 1000000*h^2 ≤ log X) (hc : C^2 = exp (320*h^2)) :
    C^2 ≤ X * exp (-77*h) := by
  rw [hc,← exp_log hx,← exp_add,exp_le_exp]
  nlinarith

theorem normalize {h L X C P T N A y : ℝ} (hh : 0 ≤ h) (hl : 0 < L)
    (hp : 0 < P) (ha : 1 ≤ A) (hs : X ≤ A*L*P)
    (ht : T ≤ A*L) (hn : N ≤ A*X) (hn0 : 0 ≤ N)
    (hc : C^2 ≤ X * exp (-77*h))
    (he : y^2 ≤ T*2^2*(C^2+N*exp (-77*h))/P) :
    y ≤ (2*A*(1+A))*L*exp (-6*h) := by
  have hA : 0 < A := by linarith
  have hz : C^2+N*exp (-77*h) ≤ (1+A)*(A*L*P)*exp (-77*h) := by
    calc
      _ ≤ X*exp (-77*h)+(A*X)*exp (-77*h) :=
        add_le_add hc (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
      _ = (1+A)*X*exp (-77*h) := by ring
      _ ≤ _ := by gcongr
  have he' : y^2 ≤ ((2*A*(1+A))*L*exp (-6*h))^2 := by
    refine he.trans ?_
    rw [div_le_iff₀ hp]
    calc
      _ ≤ (A*L)*2^2*((1+A)*(A*L*P)*exp (-77*h)) :=
        mul_le_mul (by gcongr) hz (by positivity) (by positivity)
      _ = (2*A*L)^2*(1+A)*exp (-77*h)*P := by ring
      _ ≤ (2*A*L)^2*(1+A)^2*exp (-6*h)^2*P := by
        have h1 : 1+A ≤ (1+A)^2 := by nlinarith
        have h2 : exp (-77*h) ≤ exp (-6*h)^2 := by
          rw [sq,← exp_add,exp_le_exp]
          linarith
        gcongr
      _ = _ := by ring
  exact le_of_sq_le_sq he' (by positivity)

#print axioms period_cost
#print axioms normalize
end
end FourSelmer.Period
