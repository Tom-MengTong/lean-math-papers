import PrimeGaps07998.StripSaving

/-! A dyadic estimate with no logarithm, even when no strip is occupied. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Finset

theorem geometric_tail {ι : Type*} (s : Finset ι) (f : ι → ℂ) (d : ι → ℝ)
    {R B P : ℝ} (hr : 0 < R) (hb : 0 ≤ B) (hp : 0 ≤ P)
    (he : ∀ x ∈ s, B < d x → f x = 0)
    (hs : ∀ D : ℝ, R ≤ D → D ≤ B → ‖∑ x ∈ s with D ≤ d x ∧ d x < 2*D, f x‖ ≤ P*D) :
    ‖∑ x ∈ s with R ≤ d x, f x‖ ≤ 2*P*B := by
  have aux (m : ℕ) (D : ℝ) (hD : R ≤ D) (hm : B < 2^m*D) :
      ‖∑ x ∈ s with D ≤ d x, f x‖ ≤ P*max 0 (2*B-D) := by
    have top {D : ℝ} (h : B < D) : (∑ x ∈ s with D ≤ d x, f x) = 0 :=
      sum_eq_zero (fun x hx => he x (mem_filter.mp hx).1 (h.trans_le (mem_filter.mp hx).2))
    induction m generalizing D with
    | zero =>
      rw [pow_zero,one_mul] at hm
      rw [top hm,norm_zero];positivity
    | succ m ih =>
      rcases le_or_gt D B with h|h
      · have ht := hr.trans_le hD
        have h₁ := ih (2*D) (by linarith) (by rw [pow_succ,mul_assoc] at hm;exact hm)
        have h₂ := hs D hD h
        rw [max_eq_right (by linarith : 0 ≤ 2*B-2*D)] at h₁
        rw [← sum_filter_add_sum_filter_not (s.filter (fun x => D ≤ d x)) (fun x => d x < 2*D),
          filter_filter,filter_filter,max_eq_right (by linarith : 0 ≤ 2*B-D)]
        have ee : (s.filter (fun x => D ≤ d x ∧ ¬ d x < 2*D)) =
            s.filter (fun x => 2*D ≤ d x) := by
          ext x
          simp only [mem_filter,not_lt]
          exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,by linarith [v.2],v.2⟩⟩
        rw [ee]
        exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
      · rw [top h,norm_zero];positivity
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (B/R) (by norm_num : (1:ℝ)<2)
  refine (aux m R le_rfl ((div_lt_iff₀ hr).mp hm)).trans ?_
  rw [show 2*P*B = P*(2*B) by ring]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hp

end PrimeGaps.Strips
