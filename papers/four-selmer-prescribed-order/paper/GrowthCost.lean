import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Budget after moving a prime. The cost exp(2h) stands for all
partition, label and swap choices *outside* a direction estimate.
Keep another exp(2h) for the number of steps. -/
open Real
namespace FourSelmer.Replace
noncomputable section

private theorem two_power_exp (m : ℕ) : (2:ℝ)^m ≤ exp m := by
  have hb : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  simpa only [←exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb m

theorem replace_cost {n l h : ℕ} (hh : 2 ≤ h) (hn : n+1 ≤ 2*h) (hl : l ≤ 2*(n+1)) :
    ((n+1:ℕ):ℝ) * ↑(2^l - 1 : ℕ) * (exp 2 * 2^n) *
      (exp (2*(h:ℝ)) * exp (-17*(h:ℝ))) ≤ exp (-6*(h:ℝ)) := by
  have hn' : ((n+1:ℕ):ℝ) ≤ 2*h := by exact_mod_cast hn
  have hn0 : ((n+1:ℕ):ℝ) ≤ exp (2*(h:ℝ)) := by linarith [add_one_le_exp (2*(h:ℝ))]
  have hl' : (↑(2^l - 1 : ℕ):ℝ) ≤ exp (4*(h:ℝ)) := by
    have h1 : l ≤ 4*h := by omega
    have h2 : (l:ℝ) ≤ 4*h := by exact_mod_cast h1
    refine le_trans ?_ ((two_power_exp l).trans (exp_le_exp.mpr h2))
    exact_mod_cast Nat.sub_le (2^l) 1
  have h2 : exp 2 ≤ exp (h:ℝ) := exp_le_exp.mpr (by exact_mod_cast hh)
  have h3 : (2:ℝ)^n ≤ exp (2*(h:ℝ)) := (two_power_exp n).trans
    (exp_le_exp.mpr (by exact_mod_cast show n ≤ 2*h by omega))
  calc
    _ ≤ exp (2*(h:ℝ)) * exp (4*(h:ℝ)) * (exp h * exp (2*(h:ℝ))) *
        (exp (2*(h:ℝ)) * exp (-17*(h:ℝ))) := by gcongr
    _ = _ := by simp only [← exp_add]; congr 1; ring

/-- A uniform constant for every fixed logarithmic power. -/
def logCost (K B : ℝ) (r : ℕ) :=
  K * B^(r+1) * ((2*(r+1):ℕ):ℝ)^(2*(r+1))

private theorem polynomial_exp {h : ℝ} (hh : 0 ≤ h) {m : ℕ} (hm : 0 < m) :
    h^m ≤ (m:ℝ)^m * exp h := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : h ≤ (m:ℝ) * exp (h/m) := by
    rw [mul_comm,← div_le_iff₀ hp]
    linarith [add_one_le_exp (h/m)]
  have hx := pow_le_pow_left₀ hh he m
  rwa [mul_pow,← exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hx

theorem log_absorb {L h K B : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hu : L ≤ B*h^2)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (r : ℕ) :
    K * L * exp (-6*h) * L^r ≤ logCost K B r := by
  have hp := polynomial_exp hh (show 0 < 2*(r+1) by omega)
  calc
    _ = K * L^(r+1) * exp (-6*h) := by ring
    _ ≤ K * (B*h^2)^(r+1) * exp (-6*h) := by gcongr
    _ = K * B^(r+1) * h^(2*(r+1)) * exp (-6*h) := by rw [mul_pow,← pow_mul]; ring
    _ ≤ K * B^(r+1) * (((2*(r+1):ℕ):ℝ)^(2*(r+1))*exp h) * exp (-6*h) := by gcongr
    _ = logCost K B r * (exp h * exp (-6*h)) := by unfold logCost; ring
    _ ≤ _ := by
      rw [← exp_add]
      exact mul_le_of_le_one_right (by unfold logCost; positivity)
        (exp_le_one_iff.mpr (by linarith))

#print axioms replace_cost
#print axioms log_absorb
end
end FourSelmer.Replace
