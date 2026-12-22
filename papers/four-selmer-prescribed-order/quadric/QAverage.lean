import QRate
import QDistances

/-! Reserve half of an arbitrary positive exponent for the divisor
factors and the other half for the twelve logarithms. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {P : ℕ} {G : Rect} {B ε : ℝ}

def logConst (ε : ℝ) :=
  exp ((1+log 5)*(ε/2)) * (Nat.factorial 12:ℝ) / (ε/2)^12

lemma logConst_pos (e : 0 < ε) : 0 < logConst ε := by unfold logConst; positivity

lemma log_cost (e : 0 < ε) (hp : 0 < P) :
    L P ^ 12 ≤ logConst ε * (P:ℝ) ^ (ε/2) := by
  have h : (0:ℝ) < P := by exact_mod_cast hp
  have hh := L_one hp
  have ht : 0 < L P := by linarith
  have he := Real.pow_div_factorial_le_exp (L P*(ε/2)) (by positivity) 12
  have he' : exp (L P*(ε/2)) = exp ((1+log 5)*(ε/2)) * (P:ℝ)^(ε/2) := by
    rw [L,log_mul (by norm_num) h.ne',Real.rpow_def_of_pos h,←exp_add]
    congr 1; ring
  rw [he',mul_pow,div_le_iff₀ (by positivity)] at he
  unfold logConst
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

lemma absorbed (e : 0 < ε) (hp : 0 < P) :
    (P:ℝ) * L P ^ 10 * ((B * (P:ℝ) ^ (10*(ε/40)))^2 * √P * L P ^ 2) ≤
      B^2 * logConst ε * (P:ℝ) ^ (3/2+ε) := by
  have h : 0 < (P:ℝ) := by exact_mod_cast hp
  calc
    _ = B^2 * ((P:ℝ) * ((P:ℝ)^(10*(ε/40)))^2 * √P) * L P ^ 12 := by ring
    _ ≤ B^2 * ((P:ℝ) * ((P:ℝ)^(10*(ε/40)))^2 * √P) *
        (logConst ε * (P:ℝ)^(ε/2)) :=
          mul_le_mul_of_nonneg_left (log_cost e hp) (by positivity)
    _ = _ := by
      have he : (P:ℝ) * ((P:ℝ) ^ (10*(ε/40)))^2 * √P * (P:ℝ)^(ε/2) =
          (P:ℝ)^(3/2+ε) := by
        rw [sq,←Real.rpow_add h,Real.sqrt_eq_rpow]
        conv_lhs => lhs; lhs; lhs; rw [←Real.rpow_one (P:ℝ)]
        rw [←Real.rpow_add h,←Real.rpow_add h,←Real.rpow_add h]
        congr 1; ring
      rw [←he]; ring

theorem average (e : 0 < ε) : ∃ A : ℝ, 0 < A ∧ ∀ (G : Rect), G.Size →
    (G.P:ℝ) * L G.P ^ 10 * (∑ l : Farey.Den G.P, rate l.val G.bad) ≤
      A * (G.P:ℝ) ^ (3/2+ε) := by
  obtain ⟨C,hC,h⟩ := small_divisors (show 0 < ε/40 by positivity)
  refine ⟨C^2 * logConst ε,mul_pos (by positivity) (logConst_pos e),fun G hG => ?_⟩
  have hp : 0 < G.P := by have := hG.big; omega
  have hl := L_one hp
  exact (mul_le_mul_of_nonneg_left (rate_sum hG (h G.P) (by positivity))
    (by positivity)).trans (absorbed e hp)

#print axioms average
end
end FourSelmer.Arc.Residue
