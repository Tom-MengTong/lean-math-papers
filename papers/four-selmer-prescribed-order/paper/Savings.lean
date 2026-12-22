import Exceptions
import ThinningBound

/-! Uniform polynomial savings in h for the nonexceptional divisors. -/

open Finset Real
namespace FourSelmer
noncomputable section

/-- Dyadic summation. The left endpoint 1 is not included. -/
theorem reciprocal_cost (A : Finset ℕ) {j : ℕ} (ha : ∀ g ∈ A, 1 < g ∧ g ≤ 2^j) :
    ∑ g ∈ A, (g : ℝ)⁻¹ ≤ (j:ℝ) := by
  have H (t : ℕ) (ht : 1 ≤ t) (B : Finset ℕ) (_ : B ⊆ A)
      (hb : ∀ g ∈ B, t < g ∧ g ≤ 2*t) : ∑ g ∈ B, (g:ℝ)⁻¹ ≤ 1 := by
    have hs : B ⊆ Ioc t (2*t) := fun g h => mem_Ioc.mpr (hb g h)
    have hc := card_le_card hs
    rw [Nat.card_Ioc] at hc
    have hcard : (B.card : ℝ) ≤ t := Nat.cast_le.mpr (by omega)
    have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
    calc
      _ ≤ ∑ _ ∈ B, (t:ℝ)⁻¹ := sum_le_sum fun g hg =>
        inv_anti₀ hp (Nat.cast_le.mpr (hb g hg).1.le)
      _ = (B.card:ℝ)*(t:ℝ)⁻¹ := by simp
      _ ≤ 1 := (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (t:ℝ)⁻¹)).trans_eq
        (mul_inv_cancel₀ hp.ne')
  simpa using dyadic_cover (f:=fun g => (g:ℝ)⁻¹) A H j A (Subset.refl _) (by simpa using ha)

def penalty (h N : ℕ) : ℝ := exp 2 * (9/10 : ℝ)^(2*h) + 400/(N:ℝ)
def penaltyCost (r : ℕ) : ℝ := (exp 2 * 10^r + 400) * (r.factorial:ℝ)

theorem penalty_nonneg (h N : ℕ) : 0 ≤ penalty h N := by unfold penalty; positivity

private theorem decay {h : ℕ} (r : ℕ) :
    (9/10 : ℝ)^(2*h) * (h:ℝ)^r ≤ 10^r * (r.factorial:ℝ) := by
  have he : (9/10:ℝ) ≤ exp (-1/10) := by linarith [Real.add_one_le_exp (-1/10)]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) he (2*h)
  rw [← Real.exp_nat_mul,show ((2*h:ℕ):ℝ) * (-1/10) = -2*(h/10:ℝ) by push_cast; ring] at h₁
  refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (Nat.cast_nonneg h) r)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (exp_saving (show 0 ≤ (h:ℝ)/10 by positivity) r)
    (by positivity : (0:ℝ) ≤ 10^r)
  refine le_trans (le_of_eq ?_) hh
  rw [div_pow]
  field_simp

theorem penalty_saving {h N : ℕ} (hn : exp (78*h) ≤ (N:ℝ)) (r : ℕ) :
    penalty h N * (h:ℝ)^r ≤ penaltyCost r := by
  have h₁ : (N:ℝ)⁻¹ ≤ exp (-2*h) := by
    rw [neg_mul,Real.exp_neg]
    exact inv_anti₀ (exp_pos _)
      ((Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) h] :
        (2:ℝ)*h ≤ 78*h)).trans hn)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (Nat.cast_nonneg h) r)).trans
    (exp_saving (Nat.cast_nonneg h) r)
  unfold penalty penaltyCost
  rw [div_eq_mul_inv 400,add_mul,add_mul,mul_assoc (exp 2),mul_assoc 400,mul_assoc (exp 2) (10^r)]
  exact add_le_add (mul_le_mul_of_nonneg_left (decay r) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

#print axioms penalty_saving
#print axioms reciprocal_cost
end
end FourSelmer
