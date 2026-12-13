import PrimeGaps07998.PlainPrices
import PrimeGaps07998.FrozenSum

/-! A possible logarithm is attached to the actual free integer, even on the first or last subinterval. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

def OpenWeight (f : ℕ → ℝ) := f = (fun _ => 1) ∨ f = (fun m : ℕ => log m)

variable {L c C d s D y z : ℝ} {a b : ℕ} {w f : ℕ → ℝ}

theorem logarithmic (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (r : Plain L d s a b) (hd : 0 ≤ D)
    (hw : ∀ q ∈ row (p L s), |w q| ≤ D) :
    |∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * log m * kernel y z q m| ≤ D*(B L^7*pay L) := by
  have ha : 0 < a := by exact_mod_cast (pos _ _).trans_le r.lo
  have hh : log b ≤ B L^2 := by
    have hh' : log b ≤ 2*L := by
      rcases Nat.eq_zero_or_pos b with rfl|hb
      · rw [Nat.cast_zero,log_zero];linarith [h.lp]
      simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr hb : (0:ℝ) < b)
        (g.m_cap h (b:=b) (by linarith [r.hi]))
    nlinarith [h.bl,h.big]
  let F (m : ℕ) := ∑ q ∈ row (p L s), w q * kernel y z q m
  have he : (∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * log m * kernel y z q m) =
      ∑ m ∈ Ioc (a-1) b, log m * F m := by
    rw [sum_comm,show Icc a b = Ioc (a-1) b by ext m;simp only [mem_Icc,mem_Ioc];omega]
    exact sum_congr rfl fun m _ => by
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
  rw [he,log_suffix]
  have hb := bp L
  have ht := pay_pos L
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range b, logStep j * (D*(B L^5*pay L)) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (logStep_pos _)]
      exact mul_le_mul_of_nonneg_left (suffix_sum h e g r hd hw (by omega)) (logStep_pos j)
    _ ≤ _ := by
      rw [← sum_mul,logStep_sum]
      exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

theorem weighted (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (r : Plain L d s a b) (hf : OpenWeight f) (hd : 0 ≤ D)
    (hw : ∀ q ∈ row (p L s), |w q| ≤ D) :
    |∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * f m * kernel y z q m| ≤ D*(B L^7*pay L) := by
  rcases hf with rfl|rfl
  · simp only [mul_one]
    exact (branch_sum h e g r hd hw).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide)) (pay_pos _).le) hd)
  · exact logarithmic h e g r hd hw

end PrimeGaps.HB
