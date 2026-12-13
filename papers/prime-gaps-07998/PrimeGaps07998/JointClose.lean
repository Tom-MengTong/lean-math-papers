import PrimeGaps07998.JointHigh
import PrimeGaps07998.JointPoint
import PrimeGaps07998.HarmonicDet

/-! The joint close-pair charge includes equality of reduced fractions,
including unequal members of the same ray. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Finset Real Ratios Saddle

variable {c C U Q H V Y N K R B w : ℝ} {S : Finset Pair} {x : Pair} {f : ℕ → ℂ}
namespace Tower
variable (h : Tower c C U Q H V Y N K R B w)
include h

theorem close_row (g : Box S K N) (hx : x ∈ S) (hf : ∀ y ∈ S, ‖f y.1‖ ≤ 1) :
    ‖∑ y ∈ S, closePart Q Y w R f x y‖ ≤
      9*Q*Ratios.g x + 600000*R*(1+log R) := by
  let T := S.filter (fun y => Ratios.dist x y < R)
  let L := T.filter (fun y => det x y = 0)
  let W := T.filter (fun y => ¬ det x y = 0)
  have hs : T ⊆ S := filter_subset _ _
  have hw : W ⊆ S := (filter_subset _ _).trans hs
  have ht (y : Pair) (hy : y ∈ W) : 0 < Ratios.dist x y ∧ Ratios.dist x y ≤ R := by
    obtain ⟨hm,hh⟩ := mem_filter.mp hy
    exact ⟨abs_pos.mpr (by exact_mod_cast hh),(mem_filter.mp hm).2.le⟩
  have hn := h.zone.qp
  have hr := h.rp
  have hl : ‖∑ y ∈ L, jointTerm Q Y w f x y‖ ≤ 9*Q*Ratios.g x := by
    have hc : (L.card:ℝ) ≤ 3*Ratios.g x := by exact_mod_cast g.zero_count hx T hs
    refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ ∈ L, 3*Q) (sum_le_sum ?_) ?_)
    · intro y hy
      exact (joint_le h.wpos (hf x hx) (hf _ (hs (mem_filter.mp hy).1))).trans
        (full_coarse h.zone.scale.qb _)
    · rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 3*Q)).trans_eq (by ring)
  have hu : ‖∑ y ∈ W, jointTerm Q Y w f x y‖ ≤ 600000*R*(1+log R) := by
    have hi := index_harmonic (g.fst_pos hx) (fun _ hy => g.same hx (hw hy)) (h.k.trans h.start) ht
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y hy =>
      h.small_point g hx (hw hy) hf (ht y hy).1 (ht y hy).2).trans ?_)
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 100000*R)).trans_eq (by ring)
  simp only [closePart,← sum_filter]
  rw [← sum_filter_add_sum_filter_not T (fun y => det x y = 0)]
  exact (norm_add_le _ _).trans (add_le_add hl hu)

theorem close_total (g : Box S K N) (hf : ∀ y ∈ S, ‖f y.1‖ ≤ 1) :
    ‖∑ x ∈ S, ∑ y ∈ S, closePart Q Y w R f x y‖ ≤
      36*Q*K*N*(1+log (2*K)) + 2400000*R*K*N*(1+log R) := by
  have hn := h.zone.qp
  have hr := h.rp
  have hl := log_nonneg (h.k.trans h.start)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => h.close_row g hx hf).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left g.gcd_mass (by positivity : 0 ≤ 9*Q))
    (mul_le_mul_of_nonneg_right g.bound_card (by positivity : 0 ≤ 600000*R*(1+log R)))).trans_eq
    (by ring)

end Tower
end PrimeGaps.Strips
