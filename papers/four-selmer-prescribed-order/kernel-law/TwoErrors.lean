import TestLaw

open Finset FourSelmer.Flip
namespace FourSelmer.TestLaw
variable {A : Type} [Fintype A]

lemma avg_norm (f : A → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) : ‖avg f‖ ≤ 1 := by
  cases isEmpty_or_nonempty A with
  | inl h => simp [avg]
  | inr h =>
    rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast
      (Fintype.card_pos : 0 < Fintype.card A)),one_mul]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hf x).trans (by simp))

lemma model_norm (r : ℕ) (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖model r f‖ ≤ 1 := by
  unfold model
  refine (norm_sum_le _ _).trans ?_
  have hm := congrArg (fun x : ℚ => (x : ℝ)) (mass r (r+1) (by omega))
  push_cast at hm
  refine le_trans (b := ∑ j ∈ range (r+1), (law r j : ℝ)) ?_ hm.le
  apply sum_le_sum
  intro j _
  have hj : (0:ℝ) ≤ law r j := by exact_mod_cast law_nonneg r j
  rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg hj]
  exact mul_le_of_le_one_right hj (hf _)

lemma count_cost (p : A → Prop) [DecidablePred p] (k B : ℕ)
    (h : Nat.card {x // p x} * 2^k ≤ Fintype.card A * B) :
    (∑ x : A, if p x then (2:ℝ) else 0) ≤
      Fintype.card A * (2 * B * (2:ℝ)⁻¹^k) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, inv_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have h' : ((univ.filter p).card : ℝ) * (2:ℝ)^k ≤ Fintype.card A * (B:ℝ) := by
    exact_mod_cast h
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

theorem two_errors [Nonempty A] (p q : A → Prop) (s t B C : ℕ)
    (hp : Nat.card {x // p x} * 2^s ≤ Fintype.card A * B)
    (hq : Nat.card {x // q x} * 2^t ≤ Fintype.card A * C)
    (f : A → ℂ) (g : ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ x, ¬p x → ¬q x → ‖f x-g‖ ≤ δ) :
    ‖avg f - g‖ ≤ δ + 2*B*(2:ℝ)⁻¹^s + 2*C*(2:ℝ)⁻¹^t := by
  classical
  have hc := Fintype.card_pos (α := A)
  have he : avg f - g = avg (fun x => f x - g) := by
    unfold avg
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div, mul_div_cancel_left₀]
    exact_mod_cast hc.ne'
  rw [he, avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ x : A, (δ + (if p x then (2:ℝ) else 0) + if q x then 2 else 0))
  · apply sum_le_sum
    intro x _
    have h2 := (norm_sub_le (f x) g).trans (add_le_add (hf x) hg)
    split <;> split <;> first | linarith | exact (h x (by assumption) (by assumption)).trans (by linarith)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith [count_cost p s B hp, count_cost q t C hq]

#print axioms two_errors
end FourSelmer.TestLaw
