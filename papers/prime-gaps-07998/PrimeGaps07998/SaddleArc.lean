import PrimeGaps07998.SaddleLocate

/-! Combining the two nonstationary pieces with the integer tiles. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Osc Real

variable {A Q X s r : ℝ} {l : ℕ}

theorem Centre.transfer (h : Centre A Q s r) (hl : 1 ≤ (l:ℝ)) (he : X = l*s^2)
    (hu : 200*(l:ℝ) ≤ A) :
    ‖(∑ q ∈ arc Q X l, value Q X q) - leading A Q s r l‖ ≤ 4000000*l*A := by
  let a := pos Q s r (-radius A)
  let b := pos Q s r (radius A)
  let S := arc Q X l
  let L := S.filter (fun q => q ≤ a)
  let T := S.filter (fun q => ¬ q ≤ a)
  let R := T.filter (fun q => b < q)
  let C := T.filter (fun q => ¬ b < q)
  have hs : 0 ≤ s := by linarith [h.ranges,h.qp]
  have hx : 0 ≤ X := by rw [he];positivity
  have hi : interval S := arc_interval h.qb hx
  have il : interval L := by
    intro u h₁ v h₂ q hq
    exact mem_filter.mpr ⟨hi u (mem_filter.mp h₁).1 v (mem_filter.mp h₂).1 hq,
      (mem_Icc.mp hq).2.trans (mem_filter.mp h₂).2⟩
  have it : interval T := by
    intro u h₁ v h₂ q hq
    exact mem_filter.mpr ⟨hi u (mem_filter.mp h₁).1 v (mem_filter.mp h₂).1 hq,
      fun hh => (mem_filter.mp h₁).2 ((mem_Icc.mp hq).1.trans hh)⟩
  have ir : interval R := by
    intro u h₁ v h₂ q hq
    exact mem_filter.mpr ⟨it u (mem_filter.mp h₁).1 v (mem_filter.mp h₂).1 hq,
      lt_of_lt_of_le (mem_filter.mp h₁).2 (mem_Icc.mp hq).1⟩
  have el := left_bound h.toScale hs hl he il (filter_subset _ _) fun _ hq =>
    h.left_gap (mem_filter.mp hq).2
  have er := right_bound h.toScale hs hl he ir ((filter_subset _ _).trans (filter_subset _ _))
    fun _ hq => h.right_gap (mem_filter.mp hq).2
  have ec : (∑ q ∈ C, value Q X q) = ∑ q ∈ near A Q s r, value Q X q := by
    have hc (q : ℤ) : q ∈ C ↔ q ∈ arc Q X l ∧ q ∈ near A Q s r := by
      simp only [C,T,S,a,b,mem_filter,near,mem_Ioc,not_le,not_lt,and_assoc]
    refine sum_subset (fun i hq => ((hc i).mp hq).2) ?_
    intro q hn hq
    apply out_support h.qp
    exact fun h' => hq ((hc q).mpr ⟨h.correct he hu hn h',hn⟩)
  have e₁ : (∑ q ∈ L, value Q X q)+(∑ q ∈ T, value Q X q) = ∑ q ∈ S, value Q X q :=
    sum_filter_add_sum_filter_not _ _ _
  have e₂ : (∑ q ∈ R, value Q X q)+(∑ q ∈ C, value Q X q) = ∑ q ∈ T, value Q X q :=
    sum_filter_add_sum_filter_not _ _ _
  change ‖(∑ q ∈ S, value Q X q) - _‖ ≤ _
  rw [← e₁,← e₂,ec,add_sub_assoc,add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add el ((norm_add_le _ _).trans
    (add_le_add er (h.near_bound l hl he)))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hl h.ap.le,h.ap]

theorem arc_bound (h : Scale A Q) (hl : 1 ≤ (l:ℝ)) (he : X = l*s^2)
    (hu : 200*(l:ℝ) ≤ A) (hs : 0 ≤ s) :
    ‖(∑ q ∈ arc Q X l, value Q X q) - leading A Q s (√(s/Q)) l‖ ≤ 4000000*l*A := by
  have hx : 0 ≤ X := by rw [he];positivity
  have hq := h.qp
  have hi : interval (arc Q X l) := arc_interval h.qb hx
  have ht : 1800000*A ≤ 4000000*l*A := by
    linarith only [mul_le_mul_of_nonneg_right hl h.ap.le,h.ap]
  by_cases hm : Q/4 ≤ s ∧ s ≤ 4*Q
  · have h₀ : 0 ≤ s/Q := by positivity
    have hh : Centre A Q s (√(s/Q)) := by
      refine ⟨h,by rw [sq_sqrt h₀,div_mul_cancel₀ _ hq.ne'],?_,?_⟩
      · rw [Real.le_sqrt (by norm_num) h₀,le_div_iff₀ hq];linarith
      · rw [Real.sqrt_le_iff];exact ⟨by norm_num,by rw [div_le_iff₀ hq];linarith⟩
    exact hh.transfer hl he hu
  · rw [leading,tent_zero hq (by rcases not_and_or.mp hm with hh|hh
                                 · left;linarith
                                 · right;linarith),Complex.ofReal_zero,zero_mul,zero_mul,mul_zero,sub_zero]
    rcases not_and_or.mp hm with hh|hh
    · refine (right_bound h hs hl he hi (Subset.refl _) ?_).trans ht
      intro q hq'
      linarith [in_support.mp (arc_support hq'),h.big₂,sq_nonneg A]
    · refine (left_bound h hs hl he hi (Subset.refl _) ?_).trans ht
      intro q hq'
      linarith [in_support.mp (arc_support hq'),h.big₂,h.sqm]
end PrimeGaps.Saddle
