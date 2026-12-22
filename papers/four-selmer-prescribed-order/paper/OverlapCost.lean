import MovingRatio

/-! Section 8 needs the exponent 77. The coarse pool certificate alone
does not suffice. Reuse the sharper fixed-class PNT lower bound. -/
open Real Finset Filter
namespace FourSelmer
noncomputable section

theorem window_sharp {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (ha : Allowed A) (hne : A.Nonempty) :
    ∀ᶠ h : ℕ in atTop, exp (159/2*(h:ℝ)) ≤ ((window A h).card:ℝ) := by
  filter_upwards [window_density ha hne,eventually_ge_atTop (6400*M.totient)] with h hd ht
  have ht' : 6400*(M.totient:ℝ) ≤ h := by exact_mod_cast ht
  have h0 : (0:ℝ) ≤ h := by positivity
  have he : 400*(M.totient:ℝ)*h ≤ exp (h/2:ℝ) := by
    calc
      _ ≤ ((h:ℝ)/4+1)^2 := by nlinarith [mul_le_mul_of_nonneg_right ht' h0]
      _ ≤ exp (h/4:ℝ)^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ = _ := by rw [sq,← exp_add]; congr 1; ring
  apply le_of_mul_le_mul_left _ (exp_pos (h/2:ℝ))
  rw [← exp_add, show (h:ℝ)/2+159/2*h = 80*h by ring]
  exact hd.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

theorem overlap_exp {n h : ℕ} (hh : 512 ≤ h) (hn : n+1 ≤ 2*h) :
    ((n:ℝ)+1)^2 * (exp 2 * 2^n) ≤ exp (-77*(h:ℝ)) * exp (159/2*(h:ℝ)) := by
  have hh' : (512:ℝ) ≤ h := by exact_mod_cast hh
  have hn' : (n:ℝ)+1 ≤ 2*h := by exact_mod_cast hn
  have ha : (n:ℝ)+1 ≤ exp (h/8:ℝ) := by
    calc
      _ ≤ ((h:ℝ)/16+1)^2 := by nlinarith
      _ ≤ exp (h/16:ℝ)^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ = _ := by rw [sq,← exp_add]; congr 1; ring
  have hb : exp 2 ≤ exp (h/4:ℝ) := exp_le_exp.mpr (by linarith)
  have hc : (2:ℝ)^n ≤ exp (2*h:ℝ) := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h2 n).trans ?_
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  calc
    _ ≤ exp (h/8:ℝ)^2 * (exp (h/4:ℝ) * exp (2*h:ℝ)) := by gcongr
    _ = _ := by simp only [sq,← exp_add]; exact congrArg exp (by ring)

theorem overlap_step {n h : ℕ} {Q : Finset ℕ} (hh : 512 ≤ h)
    (hn : n+1 ≤ 2*h) (H : Statistics h Q) (hl : exp (159/2*(h:ℝ)) ≤ Q.card) :
    ((n:ℝ)+1)^2 * count n Q ≤ exp (-77*(h:ℝ))*count (n+1) Q := by
  have hQ := (exp_pos _).trans_le hl
  have hp := (H.tuples (n+1) hn).1
  apply le_of_mul_le_mul_right _ hQ
  calc
    _ = ((n:ℝ)+1)^2 * (Q.card * count n Q) := by ring
    _ ≤ ((n:ℝ)+1)^2 * (exp 2 * (2^n * count (n+1) Q)) :=
      mul_le_mul_of_nonneg_left (Replace.tuple_cost H hn) (sq_nonneg _)
    _ = (((n:ℝ)+1)^2 * (exp 2 * 2^n)) * count (n+1) Q := by ring
    _ ≤ exp (-77*(h:ℝ)) * Q.card * count (n+1) Q :=
      mul_le_mul_of_nonneg_right ((overlap_exp hh hn).trans
        (mul_le_mul_of_nonneg_left hl (exp_pos _).le)) hp.le
    _ = _ := by ring

#print axioms window_sharp
#print axioms overlap_step
end
end FourSelmer
