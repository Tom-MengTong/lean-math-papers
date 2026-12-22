import NDAbsorb

/-! Comparing inverse powers of log X and inverse powers of h. -/
open Real Filter
noncomputable section
namespace FourSelmer.Gaussian

def exponent (u : ℝ) := ⌈3*u⌉₊

structure Comparable (h : ℕ) (X : ℝ) : Prop where
  big : 40 ≤ h
  low : (h:ℝ) ≤ log X
  upper : log X ≤ (h:ℝ)^3

variable {h : ℕ} {κ X : ℝ}

theorem compatible (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) :
    ∀ᶠ X in atTop, Comparable (height κ X) X := by
  have t := height_tends hk
  filter_upwards [eventually_ge_atTop (1:ℝ),t.eventually (eventually_ge_atTop (40:ℕ)),
    (tendsto_natCast_atTop_atTop.comp t).eventually (eventually_ge_atTop (4/κ))]
    with X hx hh h
  obtain ⟨a,b⟩ := height_bounds hk hx (by omega)
  refine ⟨hh,?_,b.trans ?_⟩
  · have d : (40:ℝ) ≤ height κ X := by exact_mod_cast hh
    have u : κ ≤ 1 := hu.trans (by norm_num)
    nlinarith [mul_le_of_le_one_left (log_nonneg hx) u]
  · change 4/κ ≤ height κ X at h
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

namespace Comparable
variable (H : Comparable h X)
include H

lemma pos : 0 < h := lt_of_lt_of_le (by decide) H.big
lemma one : (1:ℝ) ≤ h := by exact_mod_cast H.pos
lemma log_pos : 0 < log X := zero_lt_one.trans_le (H.one.trans H.low)

lemma transfer {C : ℝ} (hc : 0 ≤ C) (ht : C ≤ h) (n : ℕ) :
    C / (log X)^((n+1:ℕ):ℝ) ≤ saving h n := by
  rw [Real.rpow_natCast,saving]
  have hp := H.pos
  refine (div_le_div_of_nonneg_left hc (by positivity : 0 < (h:ℝ)^(n+1))
    (pow_le_pow_left₀ (by positivity) H.low _)).trans ((div_le_div_of_nonneg_right ht (by positivity)).trans_eq ?_)
  rw [pow_succ]
  field_simp

lemma cover {u : ℝ} (hu : 0 ≤ u) : log X ^ u ≤ (h:ℝ)^(exponent u) := by
  have e := Real.rpow_le_rpow H.log_pos.le H.upper hu
  rw [←rpow_natCast_mul (by positivity)] at e
  refine e.trans ?_
  rw [←rpow_natCast]
  exact rpow_le_rpow_of_exponent_le H.one (by norm_num;exact Nat.le_ceil _)

lemma exceptions {d : ℝ} (hd : 0 ≤ d) :
    2 * saving h (exponent d + 1) ≤ 1/(log X)^d := by
  have p := H.log_pos
  have q := H.pos
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) (H.cover hd))
  change _ ≤ saving h (exponent d)
  rw [←saving_succ H.pos (exponent d),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 2 ≤ h by have := H.big;omega))
    (saving_pos H.pos _).le

end Comparable
#print axioms compatible
#print axioms Comparable.transfer
#print axioms Comparable.exceptions
end FourSelmer.Gaussian
