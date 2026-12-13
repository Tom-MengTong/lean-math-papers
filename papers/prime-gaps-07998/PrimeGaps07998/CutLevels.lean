import PrimeGaps07998.EdgePrice

/-! The true two cutoffs and the one-sided cost of freezing a single coordinate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {L c C x y z t : ℝ}

theorem Ample.shift (h : Ample L c C) {a b : ℝ} (he : δ+a ≤ b) :
    2*p L a ≤ p L b := by
  refine (mul_le_mul_of_nonneg_right (by linarith [h.big] : 2 ≤ B L) (pos _ _).le).trans ?_
  rw [B,pmul]
  exact pmono h.lp.le he

theorem Ample.floored (h : Ample L c C) (hx : p L 0.99 ≤ x) (hu : x ≤ p L 1.3) :
    Level L ⌊x⌋₊ := by
  have hp := pone h.lp.le (show 0 ≤ 0.9 by norm_num)
  have hs := h.shift (a:=0.9) (b:=0.99) (by norm_num [δ,ρ,Grouping.α])
  exact ⟨by linarith [Nat.lt_floor_add_one x],(Nat.floor_le ((pos _ _).le.trans hx)).trans hu⟩

theorem Ample.low_cut (h : Ample L c C) : Level L (cutoff L β) :=
  h.floored (pmono h.lp.le (by norm_num [β])) (pmono h.lp.le (by norm_num [β]))

theorem Ample.high_cut (h : Ample L c C) (g : Regime L y z (exp (t*L))) (ht : 4/5 ≤ t) :
    Level L (top L t y) := by
  apply h.floored
  · exact (pmono h.lp.le (by norm_num : (0.99:ℝ) ≤ 1)).trans
      ((pe L).trans_le ((le_div_iff₀ (exp_pos _)).mpr g.thin))
  · have hu : y/exp (t*L) ≤ 2*p L (2-t) := by
      rw [div_le_iff₀ (exp_pos _)]
      change y ≤ 2*p L (2-t)*p L t
      rw [mul_assoc,pmul,sub_add_cancel,show p L 2 = exp L ^ 2 by
        rw [← pe L,ppow];norm_num]
      exact g.ord.trans g.high
    exact hu.trans (h.shift (by unfold δ ρ Grouping.α;linarith))

def gate (A T k : ℕ) : ℝ := if k ∈ Ioc A T then 1 else 0
theorem gate_le (A T k : ℕ) : |gate A T k| ≤ 1 := by unfold gate;split <;> simp
theorem freeze_switch {m n k : ℕ} (hm : n ≤ m) (hr : (m:ℝ) ≤ n*(1+thin L))
    (A T : ℕ) (hd : gate A T (k*m) ≠ gate A T (k*n)) :
    k*m ∈ edge L A ∨ k*m ∈ edge L T := by
  have hs (i : ℕ) (hi : k*n ≤ i) (hi' : i < k*m) : k*m ∈ edge L i := by
    have ht := tp L
    rw [edge,mem_win (by positivity) (by unfold right;positivity),right]
    refine ⟨by exact_mod_cast hi',?_⟩
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)).trans ?_
    rw [← mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)
  have hh := Nat.mul_le_mul_left k hm
  simp only [gate,mem_Ioc] at hd
  split_ifs at hd <;> first | contradiction | exact .inl (hs _ (by omega) (by omega)) |
    exact .inr (hs _ (by omega) (by omega))

end PrimeGaps.HB
