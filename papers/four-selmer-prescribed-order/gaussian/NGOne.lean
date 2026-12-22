import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A one-step logarithmic bound for symmetric Bernoulli mass.
Retain the quadratic terms with opposite signs. -/
open Real Finset
noncomputable section
namespace FourSelmer.Gaussian

lemma log_two_terms {u : ℝ} (hu : |u| ≤ 1/2) :
    |log (1-u) + u + u^2/2| ≤ 2*|u|^3 := by
  have e := abs_log_sub_add_sum_range_le (show |u| < 1 by linarith) 2
  norm_num [sum_range_succ] at e
  rw [show log (1-u)+u+u^2/2 = u+u^2/2+log (1-u) by ring]
  refine e.trans ((div_le_iff₀ (by linarith : 0 < 1-|u|)).mpr ?_)
  nlinarith [mul_nonneg (show 0 ≤ |u|^3 by positivity) (show 0 ≤ 1/2-|u| by linarith)]

lemma adjacent_log {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ 1/2) :
    |log (1-u) - log (1+v) + (u+v)| ≤ (v^2-u^2)/2 + 4*v^3 := by
  have e := log_two_terms (by rw [abs_of_nonneg hu]; exact hv.trans hw : |u| ≤ 1/2)
  have i : 0 ≤ v := hu.trans hv
  have d := log_two_terms (by rw [abs_neg,abs_of_nonneg i]; exact hw : |-v| ≤ 1/2)
  rw [abs_of_nonneg hu,abs_le] at e
  rw [sub_neg_eq_add,abs_neg,abs_of_nonneg i,abs_le] at d
  have h₂ := pow_le_pow_left₀ hu hv 2
  have h₃ := pow_le_pow_left₀ hu hv 3
  rw [abs_le];constructor <;> linarith

lemma bernoulli_step {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (hx : y+1 ≤ h) :
    |log (2*h-y) - log (2*h+y+1) + ((y+1)^2-y^2)/(2*h)| ≤
      (y+1)/h^2 + (y+1)^3/h^3 := by
  have pos : 0 < 2*h := by positivity
  have e := adjacent_log (div_nonneg hy pos.le)
    (div_le_div_of_nonneg_right (show y ≤ y+1 by linarith) pos.le)
    (show (y+1)/(2*h) ≤ 1/2 by rw [div_le_iff₀ pos];linarith)
  rw [show 1-y/(2*h)=(2*h-y)/(2*h) by field_simp,
    show 1+(y+1)/(2*h)=(2*h+y+1)/(2*h) by field_simp;ring,
    log_div (by linarith) pos.ne',log_div (by linarith) pos.ne'] at e
  refine le_trans (le_of_eq (congrArg abs ?_)) (e.trans ?_)
  · field_simp;ring
  field_simp
  nlinarith [mul_nonneg hh.le hy,pow_nonneg hy 3]

#print axioms bernoulli_step
end FourSelmer.Gaussian
