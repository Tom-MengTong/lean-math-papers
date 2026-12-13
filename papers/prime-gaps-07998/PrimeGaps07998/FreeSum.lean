import PrimeGaps07998.OpenCoordinate

/-! Restore the original product gate after summing the free segments, with one global edge bill. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

def boxPrice (L : ℝ) := B L^100*goal L
theorem box_pos (L : ℝ) : 0 < boxPrice L := mul_pos (pow_pos (bp L) _) (gp L)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L c C d s y z : ℝ}
  {i : ι} {A : Sets ι} {G : Finset ι} {f : Weights ι} {N T : ℕ}

theorem frozen_cost (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (hd : Fintype.card ι ≤ 16) (ha : Positive A) (hf : Small L A f)
    (hrow : ∀ v ∈ grid A (others i), prodAt (others i) v ∈ row (p L s))
    (hop : OpenWeight (f i)) (hs : Connected (A i))
    (hm : ∀ m ∈ A i, p L (1+d-s) ≤ m ∧ (m:ℝ)+1 ≤ 2*p L (1+d-s))
    (N T : ℕ) (G : Finset ι) :
    |frozen A f N T y z (coarse L (p L (1+d-s)) G i)| ≤ B L^40*goal L := by
  let R := p L (1+d-s)
  have hr : 0 < R := pos _ _
  have hh (j) : |wholeSum A i (exposed L R G i f N T j) (f i)
      (chunk L R (A i) j) y z| ≤ B L^39*pay L := by
    refine open_coordinate h e g hd ha hrow ?_ hop (hs.fiber (tick_mono L hr) j)
      (fun _ ht => hm _ (mem_filter.mp ht).1)
    intro v hv
    rw [exposed,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gate_le _ _ _)).trans (hf.wt h hd hv)
  rw [coarse_eq _ _ _ _ _ _ _ hr (fun m ht => by linarith [(hm m ht).2])]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hh j)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hp := pay_pos L
  have hb := bp L
  refine (mul_le_mul_of_nonneg_right (ticks_card h) (by positivity)).trans ?_
  have hx : p L ρ * pay L ≤ goal L := by
    rw [pay,pmul]
    exact pmono h.lp.le (by linarith [rho_pos])
  calc
    _ = (2*B L^39)*(p L ρ * pay L) := by ring
    _ ≤ B L^40 * goal L := by
      apply mul_le_mul _ hx (mul_nonneg (pos _ _).le hp.le) (by positivity)
      rw [show B L^40 = B L * B L^39 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [h.big]) (by positivity)

theorem free_total (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (hN : Level L N) (hT : Level L T) (hd : Fintype.card ι ≤ 16) (ha : Positive A)
    (hf : Small L A f) (hq : ∀ x ∈ full A, (prodAt Gᶜ x:ℝ) ≤ p L 2)
    (hi : i ∈ G) (hrow : ∀ v ∈ grid A (others i), prodAt (others i) v ∈ row (p L s))
    (hop : OpenWeight (f i)) (hs : Connected (A i))
    (hm : ∀ m ∈ A i, p L (1+d-s) ≤ m ∧ (m:ℝ)+1 ≤ 2*p L (1+d-s)) :
    |total A G f N T y z| ≤ boxPrice L := by
  have h₁ := frozen_cost h e g hd ha hf hrow hop hs hm N T G
  have h₂ := coarse_price h e hN hT hd ha hf hq hi (pos L (1+d-s)) (fun _ ht => (hm _ ht).1)
  have h₃ := abs_sub_abs_le_abs_sub (total A G f N T y z) (frozen A f N T y z (coarse L (p L (1+d-s)) G i))
  have he : B L^40+B L^34 ≤ B L^100 := by
    have hh := mul_le_mul_of_nonneg_right (by linarith [h.big] : 2 ≤ B L)
      (by positivity : 0 ≤ B L^40)
    rw [← pow_succ'] at hh
    refine le_trans ?_ (hh.trans (pow_le_pow_right₀ h.one (by decide)))
    rw [two_mul]
    exact add_le_add le_rfl (pow_le_pow_right₀ h.one (by decide))
  unfold boxPrice
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right he (gp L).le]

end PrimeGaps.HB
