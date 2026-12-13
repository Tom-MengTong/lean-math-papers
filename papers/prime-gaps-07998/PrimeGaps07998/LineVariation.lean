import PrimeGaps07998.WeightedLine

/-! Relative change of the actual determinant quotient. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Real Osc Set
variable {s : Line} {T N K D j i c x : ℝ} {t : ℤ}

theorem rate_small (h : s.Good T 2 c x) : |s.first T x| ≤ 3 := by
  obtain ⟨⟨ha,hb⟩,⟨hm,hn⟩,⟨hp,hq⟩⟩ := h.2.1.1
  unfold first p1
  rw [abs_le]; constructor <;> linarith

theorem Block.ratio_limits (h : s.Block T K N D j i 1) (p : s.Piece N D x) :
    D/(4*N^2) ≤ s.ratio x ∧ s.ratio x ≤ (2*D)/N^2 := by
  have hn := h.hN
  have hm := hn.trans_le p.1.1
  have hv := hn.trans_le p.2.1.1
  have hd := h.hD
  unfold ratio
  constructor
  · refine div_le_div₀ (hd.le.trans p.2.2.1) p.2.2.1 (by positivity) ?_
    rw [show 4*N^2 = (2*N)*(2*N) by ring]; gcongr; exact p.1.2; exact p.2.1.2
  · refine div_le_div₀ (by positivity) p.2.2.2 (by positivity) ?_
    rw [sq N];gcongr;exact p.1.1;exact p.2.1.1

theorem Block.ratio_step (h : s.Block T K N D j i 1) (hsmall : 4*D/(K*N) ≤ 1)
    (hp : ∀ y ∈ Icc x (x+1), s.Piece N D y) :
    |s.ratio x - s.ratio (x+1)| ≤ 48/T*s.ratio x := by
  have ht := h.hT
  have hw : x < x+1 := by linarith
  have hg (t : ℝ) (ht : t ∈ Icc x (x+1)) := h.good (hp t ht) hsmall le_rfl
  have hd (t : ℝ) (hm : t ∈ Icc x (x+1)) := (hg t hm).1.dratio ht
  have hc : ContinuousOn s.ratio (Icc x (x+1)) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ s.ratio (Ioo x (x+1)) :=
    fun t hh => (hd t (Ioo_subset_Icc_self hh)).differentiableAt.differentiableWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope s.ratio hw hc hf
  have hs := Ioo_subset_Icc_self hz
  rw [add_sub_cancel_left,div_one] at he
  have hn : s.ratio z ≤ 8*s.ratio x := by
    have hh := (h.ratio_limits (hp _ (left_mem_Icc.mpr hw.le))).1
    refine (h.ratio_limits (hp z hs)).2.trans ?_
    linarith only [hh,show 2*D/N^2=8*(D/(4*N^2)) by ring]
  rw [abs_sub_comm,← he,(hd z hs).deriv,abs_div,abs_of_pos ht,abs_mul,abs_mul,
    abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_pos (hg z hs).1.ratio_pos]
  have hl := mul_le_mul (mul_le_mul_of_nonneg_left (rate_small (hg z hs))
    (show (0:ℝ) ≤ 2 by norm_num)) hn (hg z hs).1.ratio_pos.le (by norm_num)
  exact (div_le_div_of_nonneg_right hl ht.le).trans_eq (by ring)

structure Weight (f : ℝ → ℂ) : Prop where
  small : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ 2
  regular : ∀ x y : ℝ, 0 < x → 0 < y → ‖f x - f y‖ * x ≤ 25*|x-y|

theorem Block.variation (h : s.Block T K N D j i 1) (hsmall : 4*D/(K*N) ≤ 1)
    (ht : 0 ≤ t) (hp : ∀ y ∈ Icc 0 (t:ℝ), s.Piece N D y) {f : ℝ → ℂ} (hf : Weight f) :
    mass (fun k => f (s.ratio k)) 0 t ≤ 1202 := by
  have htt := h.hT
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have hw : (t:ℝ) ≤ T := by
    simpa using h.width (hp _ (left_mem_Icc.mpr ht')) (hp _ (right_mem_Icc.mpr ht'))
  have hr {x : ℝ} (hx : x ∈ Icc 0 (t:ℝ)) := (h.good (hp _ hx) hsmall le_rfl).1.ratio_pos
  have hv (k : ℤ) (hk : k ∈ Finset.Ico 0 t) :
      ‖f (s.ratio k)-f (s.ratio ↑(k+1))‖ ≤ 1200/T := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
    have hl' : 0 ≤ (k:ℝ) := by exact_mod_cast hl
    have hu' : (k:ℝ)+1 ≤ t := by exact_mod_cast Int.add_one_le_of_lt hu
    have h₁ := hr (show (k:ℝ) ∈ Icc 0 (t:ℝ) from ⟨hl',by linarith⟩)
    have h₂ := hr (show (k:ℝ)+1 ∈ Icc 0 (t:ℝ) from ⟨by linarith,hu'⟩)
    push_cast
    apply (mul_le_mul_iff_of_pos_right h₁).mp
    refine (hf.regular _ _ h₁ h₂).trans ?_
    have hg := h.ratio_step (x:=k) hsmall (fun y hy => hp _ (Icc_subset_Icc hl' hu' hy))
    exact (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 25)).trans_eq (by ring)
  unfold mass
  refine (add_le_add (hf.small _ (hr (right_mem_Icc.mpr ht'))) (Finset.sum_le_sum hv)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Int.card_Ico,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg ht]
  have hm := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1200/T by positivity)
  rw [mul_div_cancel₀ _ htt.ne'] at hm
  linarith

end PrimeGaps.Lines.Line
