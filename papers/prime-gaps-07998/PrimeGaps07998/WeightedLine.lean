import PrimeGaps07998.ShortSegment
import PrimeGaps07998.AbelWeight

/-! A non-normalized bound with the original lattice phase, both
orientations and an arbitrary complex amplitude of finite variation. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Set Osc Real

def center (s : Line) (N D : ℝ) := s.C * √(D/(N*N))

theorem phase_compare {s : Line} {N D x : ℝ}
    (hn : 0 < N) (hd : 0 < D) (hC : 0 < s.C) (u : s.Piece N D x) :
    s.phase x ∈ Icc (s.center N D/2) (2*s.center N D) := by
  have hm := hn.trans_le u.1.1
  have hm' := hn.trans_le u.2.1.1
  have hd' := hd.trans_le u.2.2.1
  have hf : D/(N*N)/4 ≤ s.ratio x := by
    rw [show D/(N*N)/4 = D/(2*N*(2*N)) by ring]
    exact div_le_div₀ hd'.le u.2.2.1 (by positivity)
      (mul_le_mul u.1.2 u.2.1.2 hm'.le (by positivity))
  have hg : s.ratio x ≤ 4*(D/(N*N)) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by linarith [u.2.2.2]) (by positivity)
      (mul_le_mul u.1.1 u.2.1.1 hn.le hm.le)
  have hf' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hf) hC.le
  have hg' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hg) hC.le
  rw [sqrt_div (by positivity)] at hf'
  rw [sqrt_mul (by positivity)] at hg'
  have hr : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
  rw [hr] at hf' hg'
  unfold phase center
  exact ⟨by linarith,by linarith⟩

theorem weighted_short_segment (A : ℝ) (hA : 1 ≤ A) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ (s : Line) (T K N D j j' σ S : ℝ) (a b : ℤ) (w : ℤ → ℂ) (F : ℝ → ℝ),
    s.Block T K N D j j' σ → 4*D/(K*N) ≤ c → 1 ≤ T → 1 ≤ S → 0 < s.C →
    s.center N D ∈ Icc (S^6/A) (A*S^6) →
    (∀ t ∈ Icc (a:ℝ) b, s.Piece N D t) → F = s.phase ∨ F = -s.phase →
    ‖weighted w (sample F) a b‖ ≤ mass w a b * (C*T*(S/√T + 1/S)) := by
  have ha : 0 < A := by linarith
  obtain ⟨c,C,hc,hc',hC,h⟩ := short_segment (2*A) (by linarith)
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro s T K N D j j' σ S a b w F H he ht hs hsc hm hp hF
  have ht' := H.hT
  have hs' : 0 < S := by linarith
  by_cases hab : a ≤ b
  · refine weighted_bound w _ hab ?_
    intro k hk
    obtain ⟨_,hkb⟩ := Finset.mem_Icc.mp hk
    have hu : ∀ t ∈ Icc (a:ℝ) k, s.Piece N D t :=
      fun t hx => hp _ ⟨hx.1,hx.2.trans (Int.cast_le.mpr hkb)⟩
    have hv : ∀ t ∈ Icc (a:ℝ) k, s.phase t ∈ Icc (S^6/(2*A)) (2*A*S^6) := by
      intro t hx
      obtain ⟨hl,hr⟩ := phase_compare H.hN H.hD hsc (hu t hx)
      rw [show S^6/(2*A) = S^6/A/2 by ring]
      exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
    have step := h s T K N D j j' σ S a k H he ht hs hu hv
    have eq : C*T*(S/√T + 1/S) = C*(S*√T + T/S) := by
      have hh := sqrt_pos.mpr ht'
      field_simp
      linear_combination -S^2 * (sq_sqrt ht'.le)
    rw [eq]
    rcases hF with rfl|rfl
    · exact step
    · rwa [segment_opposite]
  · rw [weighted,Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab),Finset.sum_empty,norm_zero]
    exact mul_nonneg (mass_nonneg w a b) (by positivity)

end PrimeGaps.Lines.Line
