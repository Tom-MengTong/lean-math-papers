import PrimeGaps07998.TagBudget

/-! All triples (q,a,v) are counted separately. In particular, coinciding
products have their full multiplicity, without a divisor-function loss. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
variable {L t s y z : ℝ} {Q A V : ℕ} {K J : Finset ℕ}

def harmSum (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (n:ℝ)⁻¹

theorem harmSum_nn (N : ℕ) : 0 ≤ harmSum N := by unfold harmSum;positivity

theorem harmSum_cap (hl : 1 ≤ L) (hn : (Q:ℝ) ≤ exp (2*L)) : harmSum Q ≤ 3*L := by
  rcases Nat.eq_zero_or_pos Q with rfl|hp
  · simp [harmSum];linarith
  have hh := (harmonic_le_one_add_log Q).trans ((Fejer.log_bounds hl hp hn).1)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simpa only [harmSum,Rat.cast_inv,Rat.cast_natCast] using hh

def cube (L : ℝ) (Q A V : ℕ) :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ Icc 1 A, ∑ v ∈ Icc 1 V, freeCost L (↑(v*a)*q)

theorem cube_exact (L : ℝ) (Q A V : ℕ) : cube L Q A V =
    ((Q:ℝ)*A*V)*exp (0.56*L) +
    4*exp (0.96*L)*(harmSum Q*harmSum A*harmSum V) := by
  have h (q a v : ℕ) : freeCost L (↑(v*a)*q) =
      exp (0.56*L) + 4*exp (0.96*L) * (q:ℝ)⁻¹ * (a:ℝ)⁻¹ * (v:ℝ)⁻¹ := by
    simp only [freeCost,div_eq_mul_inv,Nat.cast_mul,mul_inv_rev]
    ring
  simp only [cube,h,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    ← mul_sum,← sum_mul,harmSum]
  ring

theorem cube_bound (hl : 1 ≤ L) (hQ : (Q:ℝ) ≤ exp (2*L)) (hA : (A:ℝ) ≤ exp (2*L))
    (hV : (V:ℝ) ≤ exp (2*L)) (hp : (Q:ℝ)*A*V ≤ 2*exp (0.42*L)) :
    cube L Q A V ≤ 110*L^3*exp (0.98*L) := by
  rw [cube_exact]
  have hs : 1 ≤ L^3 := one_le_pow₀ hl
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hh := mul_le_mul (mul_le_mul (harmSum_cap hl hQ) (harmSum_cap hl hA)
    (harmSum_nn _) (by positivity)) (harmSum_cap hl hV) (harmSum_nn _) (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_right hp (exp_pos (0.56*L)).le)
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith : 0.96*L ≤ 0.98*L)) (by norm_num : (0:ℝ) ≤ 4)) hh
      (mul_nonneg (mul_nonneg (harmSum_nn _) (harmSum_nn _)) (harmSum_nn _)) (by positivity))).trans ?_
  rw [mul_assoc 2,← exp_add,show 0.42*L + 0.56*L = 0.98*L by ring]
  linarith only [mul_le_mul_of_nonneg_right hs (exp_pos (0.98*L)).le]

theorem cap_height (hl : 0 ≤ L) (ht : t ≤ β) : (tagCap L t:ℝ) ≤ exp (2*L) :=
  (cap_le L t).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by unfold β at ht;linarith : t-0.79 ≤ 2) hl))

theorem cutV_height (h : Regime L y z (exp (t*L))) (ht : Tag L t K) (s : ℝ) :
    (cutV L t s y:ℝ) ≤ exp (2*L) := by
  have hh := free_length h.ends.large (le_refl (1:ℝ)) (N:=top L t y)
    (by
      rw [mul_one]
      exact (top_le h).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [ht.bounds.1] : 2-t ≤ 1.21) h.pos.le))
        (by norm_num)))
  exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hh

theorem actual_cube (h : Regime L y z (exp (t*L))) (ht : Tag L t K) (hs : Tag L s J)
    (hV : (V:ℝ) ≤ exp (2*L)) (hv : (V:ℝ) ≤ 2*exp ((2-t-s)*L)) :
    cube L (tagCap L t) (tagCap L s) V ≤ 110*L^3*exp (0.98*L) := by
  refine cube_bound (by linarith [h.large]) (cap_height h.pos.le ht.bounds.2)
    (cap_height h.pos.le hs.bounds.2) hV ?_
  refine (mul_le_mul (mul_le_mul (cap_le L t) (cap_le L s) (Nat.cast_nonneg _)
    (by positivity)) hv (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← exp_add,← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,← exp_add]
  ring_nf

end PrimeGaps.Sharp
