import PrimeGaps07998.WeightedRow

/-! Restore every auxiliary tuple on the long side without imposing a distinctness condition on the product. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L c C d s y z : ℝ} {i : ι} {A : Sets ι} {w : Tuple ι → ℝ}
  {f : ℕ → ℝ} {S : Finset ℕ}

theorem whole_collect (f : ℕ → ℝ) (w : Tuple ι → ℝ) (y z : ℝ) (i : ι)
    (A : Sets ι) (S T : Finset ℕ)
    (ht : ∀ v ∈ grid A (others i), prodAt (others i) v ∈ T) :
    wholeSum A i w f S y z = ∑ q ∈ T, ∑ m ∈ S,
      collect (grid A (others i)) (prodAt (others i)) w q * f m * kernel y z q m := by
  rw [wholeSum,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_assoc]
  exact reindex ht w (fun q => f m * kernel y z q m)

theorem open_coordinate (h : Ample L c C) (e : Fejer.Ends L y z) (g : Branch d s)
    (hd : Fintype.card ι ≤ 16) (ha : Positive A)
    (hrow : ∀ v ∈ grid A (others i), prodAt (others i) v ∈ row (p L s))
    (hw : ∀ v ∈ grid A (others i), |w v| ≤ B L^16)
    (hf : OpenWeight f) (hs : Connected S)
    (hm : ∀ m ∈ S, p L (1+d-s) ≤ m ∧ (m:ℝ)+1 ≤ 2*p L (1+d-s)) :
    |wholeSum A i w f S y z| ≤ B L^39*pay L := by
  have hh := pay_pos L
  have hb := bp L
  rcases S.eq_empty_or_nonempty with rfl|he
  · simp [wholeSum];positivity
  obtain ⟨a,ha',b,hb',rfl⟩ := hs.interval he
  have hq (q) (hq : q ∈ row (p L s)) :
      |collect (grid A (others i)) (prodAt (others i)) w q| ≤ B L^32 := by
    have hu := ((in_row (g.base h)).mp hq).2.trans (g.q_cap h)
    exact h.collect_grid hd ha hw (hu.trans (pmono h.lp.le (by norm_num)))
  have gr : Plain L d s a b := ⟨(hm _ ha').1,(hm _ hb').2⟩
  rw [whole_collect _ _ _ _ _ _ _ _ hrow]
  exact (weighted h e g gr hf (by positivity) hq).trans_eq (by ring)

end PrimeGaps.HB
