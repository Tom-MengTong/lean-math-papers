import PrimeGaps07998.FreeBranch

/-! Control each full free segment and every suffix with the same outer coefficients. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {L c C d s D y z : ℝ} {a b : ℕ} {w : ℕ → ℝ}

theorem small_row (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (hs : s ≤ 0.21) (f : Plain L d s a b) (hd : 0 ≤ D)
    (hw : ∀ q ∈ row (p L s), |w q| ≤ D) :
    |∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * kernel y z q m| ≤ D*(B L^5*pay L) := by
  have ha : 0 < a := by exact_mod_cast (pos _ _).trans_le f.lo
  have he : Icc a b = Ioc (a-1) b := by ext m;simp only [mem_Icc,mem_Ioc];omega
  have hh : ∀ q ∈ row (p L s), |∑ m ∈ Icc a b, kernel y z q m| ≤
      100000000*L^2*freeCost L q := by
    intro q hq
    have hr := (g.base h).trans ((in_row (g.base h)).mp hq).1
    rw [he]
    simpa only [Sharp.inner,kernel,div_div] using
      free_inner e hr (g.product h (b:=b) (by linarith [f.hi]) hq) (a-1)
  have hl := h.lp
  have hp := pay_pos L
  have hb := bp L
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ row (p L s), D * (100000000*L^2*freeCost L q) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_sum,abs_mul]
      exact mul_le_mul (hw _ hq) (hh _ hq) (abs_nonneg _) hd
    _ ≤ D*(100000000*L^2*(B L^2*pay L)) := by
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h.one_total g hs) (by positivity)) hd
    _ ≤ _ := by
      have ht := mul_le_mul (by linarith [h.big] : 100000000 ≤ B L)
        (pow_le_pow_left₀ hl.le h.bl 2) (sq_nonneg _) hb.le
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ B L^2*pay L)).trans_eq (by ring)) hd

theorem branch_sum (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (f : Plain L d s a b) (hd : 0 ≤ D)
    (hw : ∀ q ∈ row (p L s), |w q| ≤ D) :
    |∑ q ∈ row (p L s), ∑ m ∈ Icc a b, w q * kernel y z q m| ≤ D*(B L^5*pay L) := by
  rcases g.route with hs|hs
  · exact small_row h e g hs f hd hw
  · exact (real_row e h.basic h.law hs f hd hw).trans (mul_le_mul_of_nonneg_left h.flat hd)

theorem suffix_sum (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (f : Plain L d s a b) (hd : 0 ≤ D)
    (hw : ∀ q ∈ row (p L s), |w q| ≤ D) {l : ℕ} (hl : a ≤ l+1) :
    |∑ m ∈ Ioc l b, ∑ q ∈ row (p L s), w q * kernel y z q m| ≤ D*(B L^5*pay L) := by
  have hf : Plain L d s (l+1) b := ⟨f.lo.trans (Nat.cast_le.mpr hl),f.hi⟩
  rw [sum_comm,show Ioc l b = Icc (l+1) b by ext m;simp only [mem_Ioc,mem_Icc];omega]
  exact branch_sum h e g hf hd hw

end PrimeGaps.HB
