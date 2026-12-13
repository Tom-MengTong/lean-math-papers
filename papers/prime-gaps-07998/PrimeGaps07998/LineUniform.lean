import PrimeGaps07998.LineSeries

/-! One and the same line estimate above and below T = 2 G^(1/3).
The constant is independent of the subinterval and the frequency pair. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Set Osc Real

theorem width_of_tight {f : Aff} {X T x y : ℝ}
    (hx : f.eval x ∈ Icc X (2*X)) (hy : f.eval y ∈ Icc X (2*X))
    (hX : 0 < X) (ht : 0 < T) (he : T * |f.step| = X) :
    y-x ≤ T := by
  have hn : 0 < |f.step| := pos_of_mul_pos_right (hX.trans_eq he.symm) ht.le
  have hd : |f.eval y - f.eval x| ≤ X :=
    abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
  rw [show f.eval y - f.eval x = (y-x)*f.step by unfold Aff.eval;ring,abs_mul] at hd
  exact (le_abs_self _).trans ((mul_le_mul_iff_of_pos_right hn).mp (hd.trans_eq he.symm))

variable {s : Line} {T K N D j j' σ S C c B : ℝ} {a b : ℤ}

theorem Block.width (h : s.Block T K N D j j' σ) {x y : ℝ}
    (hx : s.Piece N D x) (hy : s.Piece N D y) : y-x ≤ T := by
  rcases h.tight with he|he
  · exact width_of_tight hx.1 hy.1 h.hN h.hT he
  · exact width_of_tight hx.2.2 hy.2.2 h.hD h.hT he

set_option maxHeartbeats 600000 in
theorem coeff_bounds :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ a b v : ℝ, (a,b,v) ∈ box 2 → |P a b v| ≤ V := by
  let f (x : ℝ × ℝ × ℝ) := |P x.1 x.2.1 x.2.2|
  have hc : Continuous f := by unfold f P p1 q1 r1;fun_prop
  obtain ⟨V,hV⟩ := (compact_box 2).bddAbove_image hc.continuousOn
  refine ⟨max 1 V,le_max_left _ _,?_⟩
  intro a b v h
  apply le_max_of_le_right
  change f (a,b,v) ≤ V
  exact hV ⟨(a,b,v),h,rfl⟩

theorem transverse_small :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Transverse 2 c := by
  obtain ⟨c,hc,hu⟩ := Lines.transverse 2
  refine ⟨min c 1,lt_min hc zero_lt_one,min_le_right _ _,?_⟩
  intro a b v hb ha hv
  exact (min_le_left c 1).trans (hu a b v hb (ha.trans (min_le_left _ _))
    (hv.trans (min_le_left _ _)))

def factor (C : ℝ) := 1083*(33*(16*C)^3) + 57

theorem Region.cancel (h : s.Region T B S C c a b) :
    ‖segment (sample s.phase) a b‖ ≤ factor C * (S*√T + T/S) := by
  have hb := h.large
  have hs := h.size
  have hp : 0 < S := by linarith
  have hp' : 0 ≤ B := by linarith
  have he : S*√T + T/S = budget B S := by
    unfold budget
    rw [h.scale,sqrt_mul hp',sqrt_sq hp.le]
    field_simp
  have hl : B ≤ budget B S := (le_mul_of_one_le_right hp' hs).trans
    (le_add_of_nonneg_left (by positivity))
  rw [he]
  refine h.full.trans ?_
  unfold bill factor
  linarith only [hb,hl]

theorem cost_short (f : ℤ → ℝ) (hab : a ≤ b)
    (hw : (b:ℝ)-a ≤ T) (ht : 1 ≤ T) (hs : 1 ≤ S) (hc : 1 ≤ C) (he : T ≤ 2*S^2) :
    ‖segment f a b‖ ≤ factor C * (S*√T + T/S) := by
  have ht' : 0 < T := by linarith
  have hs' : 0 < S := by linarith
  have hf : 4 ≤ factor C := by
    unfold factor
    linarith [show 0 ≤ 33*(16*C)^3 by positivity]
  have hr : √T ≤ 2*S := (sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hl : T ≤ 2*S*√T := by
    nlinarith only [sq_sqrt ht'.le,mul_le_mul_of_nonneg_right hr (sqrt_nonneg T)]
  have hh : ((Finset.Icc a b).card:ℝ) = (b:ℝ)-a+1 := by simpa [pad] using pad_card hab 0
  unfold Osc.segment
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e,Finset.sum_const,nsmul_eq_mul,mul_one,hh]
  exact (show (b:ℝ)-a+1 ≤ 4*(S*√T + T/S) by linarith [show 0 < T/S by positivity]).trans
    (mul_le_mul_of_nonneg_right hf (by positivity))

end PrimeGaps.Lines.Line
