import PrimeGaps07998.Rectangle

/-! Reassemble both dyadic coordinates. Fixed support restrictions are
included in the two weights. Both upper limits may be zero. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Ratios Real Finset

theorem dyadic_twice {f : ℕ → ℕ → ℂ} {C : ℝ} {N Q : ℕ} (hc : 0 ≤ C)
    (h : ∀ K t S v : ℕ, 0 < K → K ≤ t → t < 2*K → t ≤ N →
      0 < S → S ≤ v → v < 2*S → v ≤ Q →
      ‖∑ n ∈ Icc K t, ∑ r ∈ Icc S v, f n r‖ ≤ C) :
    ‖∑ n ∈ Icc 1 N, ∑ r ∈ Icc 1 Q, f n r‖ ≤
      ((Nat.log 2 N:ℝ)+1)*(((Nat.log 2 Q:ℝ)+1)*C) := by
  refine dyadic_strict (by positivity) ?_
  intro K t hk hkt ht htn
  rw [sum_comm]
  refine dyadic_strict hc ?_
  intro S v hS hsv hvr hvq
  rw [sum_comm]
  exact h K t S v hk hkt ht htn hS hsv hvr hvq

theorem log_cap {L : ℝ} (hl : 1 ≤ L) {N : ℕ} (hn : (N:ℝ) ≤ exp (2*L)) :
    (Nat.log 2 N:ℝ)+1 ≤ 5*L := by
  rcases Nat.eq_zero_or_pos N with rfl|hp
  · simp only [Nat.log_zero_right,Nat.cast_zero,zero_add];linarith
  · exact (log_bounds hl hp hn).2.1

def rectanglePrice (L u : ℝ) := 25*L^2*uniform L u

theorem rectanglePrice_nn (L u : ℝ) : 0 ≤ rectanglePrice L u :=
  mul_nonneg (by positivity) (uniform_nn L u)

variable {A R L u Y Z B D : ℝ} {N Q : ℕ} {W V : ℕ → ℂ}

theorem uniform_rectangle (h : Ends L Y Z) (hu : u ≤ 1/400)
    (hs : Size A R (exp (u*L)) (exp L))
    (hn : (N:ℝ) ≤ A) (hq : (Q:ℝ) ≤ R) (ha : 1 ≤ A) (hr : 1 ≤ R)
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ Icc 1 Q, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc 1 N, ‖W n‖ ≤ D) :
    ‖rectangle Y Z W V N Q‖ ≤ B*D*rectanglePrice L u := by
  have hl := h.large
  have hl' : 1 ≤ L := by linarith
  have hcap : A*R ≤ exp (2*L) :=
    (product_bound ha hr hs).trans (exp_le_exp.mpr (by linarith))
  have hN := log_cap hl' (hn.trans ((le_mul_of_one_le_right (by positivity) hr).trans hcap))
  have hQ := log_cap hl' (hq.trans ((le_mul_of_one_le_left (by positivity) ha).trans hcap))
  have hC : 0 ≤ B*D*uniform L u := mul_nonneg (by positivity) (uniform_nn _ _)
  unfold rectangle
  refine (dyadic_twice hC (fun _ _ _ _ => nat_block h hu hs hn hq hb hd hv hw)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hN hQ (by positivity) (by positivity)) hC).trans_eq ?_
  unfold rectanglePrice
  ring

theorem logarithmic_size {x y : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ u)
    (h₁ : 4*u+x ≤ 1) (h₂ : 6*u+2*y+3/2*x ≤ 2) :
    Size (exp (x*L)) (exp (y*L)) (exp (u*L)) (exp L) := by
  have he : √(exp (x*L)) = exp ((x*L)/2) := by
    have hh : exp (x*L) = exp ((x*L)/2)^2 := by rw [← exp_nat_mul];push_cast;ring_nf
    rw [hh,sqrt_sq (exp_pos _).le]
  refine ⟨one_le_exp_iff.mpr (by positivity),?_,?_⟩
  · rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h₁ hl]
  · rw [he,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h₂ hl]

theorem outer_rectangle (h : Ends L Y Z) (hn : (N:ℝ) ≤ exp (17/18*L))
    (hq : (Q:ℝ) ≤ exp (5/18*L)) (hv : ∀ r ∈ Icc 1 Q, ‖V r‖ ≤ 1)
    (hw : ∀ n ∈ Icc 1 N, ‖W n‖ ≤ 1) :
    ‖rectangle Y Z W V N Q‖ ≤ 25*boundConstant*L^4*exp (0.9975*L) := by
  have hl : 0 ≤ L := by linarith [h.large]
  have hs := logarithmic_size (x:=17/18) (y:=5/18) (u:=1/800) hl (by norm_num)
    (by norm_num) (by norm_num)
  refine (uniform_rectangle h (by norm_num) hs hn hq (one_le_exp_iff.mpr (by positivity))
    (one_le_exp_iff.mpr (by positivity)) zero_le_one zero_le_one hv hw).trans_eq ?_
  unfold rectanglePrice uniform
  ring_nf

end PrimeGaps.Fejer
