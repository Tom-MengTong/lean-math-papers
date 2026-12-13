import PrimeGaps07998.SaddlePartition

/-! Off the central arc the actual discrete difference is uniformly
away from its nearest integer. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Osc Real

variable {A Q X s : ℝ} {q : ℤ} {l : ℕ} {S : Finset ℤ}

theorem Scale.reserve (h : Scale A Q) (hn : q ∈ support Q) :
    gapsize A*((q:ℝ)*(q+1)) ≤ (q:ℝ)*(A^2/8) := by
  obtain ⟨hl,hu⟩ := in_support.mp hn
  have he : gapsize A * ((q:ℝ)+1) ≤ A^2/8 := by
    rw [gapsize,div_mul_eq_mul_div,div_le_iff₀ (by linarith [h.ap] : (0:ℝ)<100000*A)]
    linarith only [h.qb,h.eq,hu]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by linarith [h.qb])

theorem left_bound (h : Scale A Q) (hs : 0 ≤ s) (hl : 1 ≤ (l:ℝ)) (he : X = l*s^2)
    (hi : interval S) (ht : S ⊆ arc Q X l)
    (hg : ∀ q ∈ S, (q:ℝ)+1+A^2/8 ≤ s) :
    ‖∑ q ∈ S, value Q X q‖ ≤ 1800000*A := by
  have hx : 0 ≤ X := by rw [he];positivity
  refine (first_bound h.qp hx h.gap.1 ((l:ℤ)+1) (ht.trans arc_support) hi ?_).trans_eq
    (by unfold gapsize;field_simp;ring)
  intro q hq
  have hn := arc_support (ht hq)
  have hp : 0 < (q:ℝ) := by linarith [in_support.mp hn,h.qp]
  have hv := ((arc_test h.qb hx hn).mp (ht hq)).2
  have ha : (q:ℝ) * ((q:ℝ)+1+A^2/8) ≤ s^2 := by
    rw [sq s]
    exact mul_le_mul (by linarith [hg q hq,sq_nonneg A]) (hg q hq) (by positivity) hs
  have hw : l+gapsize A ≤ speed X q := by
    rw [speed,le_div_iff₀ (by positivity),he]
    have hm := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) l)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (q:ℝ)*(A^2/8))
    linarith only [h.reserve hn,hm,hu]
  push_cast;constructor <;> linarith [h.gap.2]

theorem right_bound (h : Scale A Q) (hs : 0 ≤ s) (hl : 1 ≤ (l:ℝ)) (he : X = l*s^2)
    (hi : interval S) (ht : S ⊆ arc Q X l)
    (hg : ∀ q ∈ S, s+A^2/8 ≤ (q:ℝ)) :
    ‖∑ q ∈ S, value Q X q‖ ≤ 1800000*A := by
  have hx : 0 ≤ X := by rw [he];positivity
  refine (first_bound h.qp hx h.gap.1 (l:ℤ) (ht.trans arc_support) hi ?_).trans_eq
    (by unfold gapsize;field_simp;ring)
  intro q hq
  have hn := arc_support (ht hq)
  have hp : 0 < (q:ℝ) := by linarith [in_support.mp hn,h.qp]
  have hv := ((arc_test h.qb hx hn).mp (ht hq)).1
  have ha : s^2 ≤ (q:ℝ) * ((q:ℝ)+1-A^2/8) := by
    rw [sq s]
    exact mul_le_mul (by linarith [hg q hq,sq_nonneg A]) (by linarith [hg q hq]) hs hp.le
  have hw : speed X q ≤ l-gapsize A := by
    rw [speed,div_le_iff₀ (by positivity),he]
    have hm := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) l)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (q:ℝ)*(A^2/8))
    linarith only [h.reserve hn,hm,hu]
  push_cast;constructor <;> linarith [h.gap.2]

end PrimeGaps.Saddle
