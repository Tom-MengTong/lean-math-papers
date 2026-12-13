import PrimeGaps07998.RouteFrame

/-! Small labeled boxes are charged once using the size of the entire Cartesian product. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

omit [DecidableEq ι] [Fintype ι] in
theorem prod_power (L : ℝ) (S : Finset ι) (w : ι → ℝ) :
    (∏ i ∈ S, p L (w i)) = p L (∑ i ∈ S, w i) := by
  simp only [p,sum_mul,Real.exp_sum]

theorem Lengths.count (l : Lengths L A w) (h : Ample L c C) (u : Profile L t A G f) :
    ((full A).card:ℝ) ≤ B L*p L (∑ i, w i) := by
  have hs (i) : Fejer.Side (A i) (p L (w i)) := by
    refine ⟨pone h.lp.le (l.nn i),fun n hn => ⟨(l.point i n hn).1,?_⟩⟩
    linarith [(l.point i n hn).2,pos L (w i)]
  rw [full,Fintype.card_piFinset,Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => Fejer.side_count (hs i))).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,prod_power]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u.dim).trans
    (by linarith [h.big])) (pos _ _).le

theorem Lengths.tiny (l : Lengths L A w) (h : Ample L c C) (u : Profile L t A G f)
    (be : Regime L y z (exp (t*L))) (hw : ∑ i, w i = 1+d) (hd : d < -0.01)
    (N T : ℕ) : |total A G f N T y z| ≤ boxPrice L := by
  unfold total
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun _ => B L^16) ?_).trans ?_)
  · intro a ha
    have hp := be.y_pos
    have hz := hp.trans_le be.ord
    have hg := u.small.wt h u.dim ((full_grid A) ▸ ha : a ∈ grid A univ)
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_right (by positivity)
      (Fejer.saw_one (by positivity) (by positivity))).trans ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) (gate_le ..)).trans hg
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (l.count h u) (by positivity)).trans ?_
  rw [hw,show B L*p L (1+d)*B L^16 = B L^17*p L (1+d) by ring]
  refine (h.gap 17 (b:=1-ρ) (by unfold δ ρ Grouping.α;push_cast;linarith)).trans ?_
  exact le_mul_of_one_le_left (gp L).le (one_le_pow₀ h.one)

end PrimeGaps.HB
