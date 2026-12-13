import PrimeGaps07998.FejerSquare

/-! Upper bound away from zero and a lower bound on a genuine short arc. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Real Osc

theorem e_pow (k : ℕ) (t : ℝ) : e (k*t) = e t ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,e_add,ih,pow_succ]

theorem away {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) (J : ℕ) :
    ‖geom J t‖ ≤ 4/t := by
  have hn : t < 1 := by linarith
  have he : geom J t = (e (J*t)-1)*kernel t := by
    rw [geom,e_pow]
    simp_rw [e_pow]
    rw [← geom_sum_mul,mul_assoc,kernel_mul ht hn,mul_one]
  have h1 : ‖e (J*t)-1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp;norm_num)
  rw [he,norm_mul]
  exact (mul_le_mul h1 (kernel_le ht le_rfl (by linarith)) (norm_nonneg _) (by norm_num)).trans_eq
    (by ring)

theorem away_sq {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) (J : ℕ) :
    F J t ≤ 16 / J / t^2 := by
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (away ht hu J) 2)
    (Nat.cast_nonneg (α:=ℝ) J)).trans_eq ?_
  ring

theorem in_arc {t : ℝ} {J : ℕ} (ht : 0 ≤ t) (hh : 8*J*t ≤ 1) :
    (J:ℝ)/2 ≤ ‖geom J t‖ := by
  have h (k : ℕ) (hk : k ∈ range J) : 1/2 ≤ (e (k*t)).re := by
    have hm : (k:ℝ) ≤ J := Nat.cast_le.mpr (mem_range.mp hk).le
    have hh' : 2*(π*(k*t)) ≤ 1 := by
      calc
        _ ≤ 2*(4*(J*t)) := by gcongr; exact pi_lt_four.le
        _ ≤ _ := by linarith
    have hp := Real.pi_pos
    rw [real_e]
    exact le_trans (by nlinarith [show 0 ≤ 2*(π*(k*t)) by positivity] :
      1/2 ≤ 1-(2*(π*(k*t)))^2/2) one_sub_sq_div_two_le_cos
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [geom,Complex.re_sum]
  exact le_trans (show (J:ℝ)/2 ≤ ∑ _k ∈ range J, (1:ℝ)/2 by simp;exact le_of_eq (by ring))
    (sum_le_sum h)

theorem lower {t : ℝ} {J : ℕ} (hj : 0 < J) (ht : 0 ≤ t) (hh : 8*J*t ≤ 1) :
    (1:ℝ)/4 ≤ F J t / J := by
  have h0 : (0:ℝ) < J := by exact_mod_cast hj
  rw [F,le_div_iff₀ h0,le_div_iff₀ h0]
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) (in_arc ht hh) 2)

end PrimeGaps.Fejer
