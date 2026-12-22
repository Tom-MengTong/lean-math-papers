import GroupedMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! An explicit finite inequality for the manuscript's two moment
orders. Use only exp(78h) for the size of the prime pool. -/
open Real
namespace FourSelmer.Replace
noncomputable section

theorem slots_small {h k : ℕ} (hh : 100 ≤ h) (hk : k ≤ 40*h) :
    (k:ℝ) ≤ exp (h/2:ℝ) := by
  have h0 : (100:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (40:ℝ)*h ≤ ((h:ℝ)/6)^3 := by
    have h1 : (8640:ℝ) ≤ (h:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) h)]
  calc
    _ ≤ 40*(h:ℝ) := by exact_mod_cast hk
    _ ≤ _ := hp
    _ ≤ exp ((h:ℝ)/6)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((h:ℝ)/6)]) 3
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- k is the half-moment. The allowance for the total mass is
425 h² at k = 10h and 1700 h² at k = 40h. -/
theorem collision_power {h k : ℕ} {Y N M : ℝ} (hY : 0 ≤ Y)
    (hn : exp (78*(h:ℝ)) ≤ N) (hk : (k:ℝ) ≤ exp ((h:ℝ)/2))
    (hm : M ≤ Y * exp (85/2*(h:ℝ)*k)) :
    (k:ℝ)^(2*k) * N^k * M ≤ N^(2*k) * (Y * exp (-(69/2)*(h:ℝ)*k)) := by
  have hN := (exp_pos _).le.trans hn
  have hc : (k:ℝ)^(2*k) * exp (85/2*(h:ℝ)*k) ≤
      N^k * exp (-(69/2)*(h:ℝ)*k) := by
    calc
      _ ≤ exp ((h:ℝ)/2)^(2*k) * exp (85/2*(h:ℝ)*k) := by gcongr
      _ = exp (78*(h:ℝ))^k * exp (-(69/2)*(h:ℝ)*k) := by
        rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
        congr 1
        push_cast
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ (k:ℝ)^(2*k) * N^k * (Y * exp (85/2*(h:ℝ)*k)) := by gcongr
    _ = (Y * N^k) * ((k:ℝ)^(2*k) * exp (85/2*(h:ℝ)*k)) := by ring
    _ ≤ (Y * N^k) * (N^k * exp (-(69/2)*(h:ℝ)*k)) := by gcongr
    _ = _ := by rw [two_mul,pow_add]; ring

theorem power_saving {h k : ℕ} {Y N M D R V : ℝ} (hh : 100 ≤ h)
    (hk : 0 < k) (hu : k ≤ 40*h) (hY : 0 ≤ Y)
    (hR : 0 ≤ R) (hs : R ≤ Y) (hn : exp (78*(h:ℝ)) ≤ N)
    (hm : M ≤ Y * exp (85/2*(h:ℝ)*k)) (hd : D ≤ Y * exp (-(69/2)*(h:ℝ)*k))
    (hp : N^(2*k) * V^(2*k) ≤ R^(2*k-1) *
      ((k:ℝ)^(2*k) * N^k * M + N^(2*k) * D)) :
    V ≤ Y * exp (-17*(h:ℝ)) := by
  have hN := (exp_pos _).trans_le hn
  have hc := collision_power hY hn (slots_small hh hu) hm
  have hd' := mul_le_mul_of_nonneg_left hd (pow_nonneg hN.le (2*k))
  have h2 : 2 * exp (-(69/2)*(h:ℝ)*k) ≤ exp (-17*(h:ℝ))^(2*k) := by
    have hh' : (100:ℝ) ≤ h := by exact_mod_cast hh
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have he : 2 ≤ exp ((h:ℝ)*k/2) :=
      le_trans (by nlinarith) (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_nat_mul]
    congr 1
    push_cast
    ring
  have H : (k:ℝ)^(2*k) * N^k * M + N^(2*k)*D ≤
      (N^(2*k)*Y) * (exp (-17*(h:ℝ)))^(2*k) := by
    refine (add_le_add hc hd').trans ?_
    convert mul_le_mul_of_nonneg_left h2
      (show 0 ≤ N^(2*k)*Y by positivity) using 1
    ring
  apply le_of_pow_le_pow_left₀ (show 2*k ≠ 0 by omega) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hN (2*k))
  refine hp.trans ((mul_le_mul_of_nonneg_left H (pow_nonneg hR _)).trans ?_)
  calc
    _ ≤ Y^(2*k-1) * (N^(2*k)*Y * (exp (-17*(h:ℝ)))^(2*k)) := by gcongr
    _ = _ := by
      rw [mul_pow Y,show Y^(2*k) = Y^(2*k-1)*Y by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring

#print axioms collision_power
#print axioms power_saving
end
end FourSelmer.Replace
