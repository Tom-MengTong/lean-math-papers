import PrimeGaps07998.OrbitCharge

/-! Diagonal and small nonzero determinants. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Finset Ratios Saddle Osc
open scoped ComplexConjugate

variable {c C U Q H V Y N K R B w : ℝ} {x y : Pair} {f : ℕ → ℂ} {S : Finset Pair}

theorem full_abs (Q X : ℝ) : ‖full Q X‖ = ‖full Q |X|‖ := by
  rcases le_total 0 X with h|h
  · rw [abs_of_nonneg h]
  have he : full Q (-X) = conj (full Q X) := by
    simp only [full,value,neg_div,e_neg,map_sum,map_mul,Complex.conj_ofReal]
  rw [abs_of_nonpos h,he,RCLike.norm_conj]

theorem full_coarse (hq : 2 ≤ Q) (X : ℝ) : ‖full Q X‖ ≤ 3*Q := by
  have hh (q : ℤ) : ‖value Q X q‖ ≤ 1 := by
    rw [value,norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (tent_nn _ _)]
    exact tent_le _ _
  have hn := Lines.Line.integer_diameter (support Q) (show 0 ≤ 2*Q by linarith)
    (fun i hi j hj _ => by linarith [in_support.mp hi,in_support.mp hj])
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q _ => hh q).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  linarith

theorem joint_le (hw : 0 < w) (hx : ‖f x.1‖ ≤ 1) (hy : ‖f y.1‖ ≤ 1) :
    ‖jointTerm Q Y w f x y‖ ≤ ‖full Q |Y*(Ratios.slope x-Ratios.slope y)|‖ := by
  rw [jointTerm,peak,norm_mul,norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (cut_nn _ _),← full_abs]
  have hc := (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  exact (mul_le_of_le_one_left (mul_nonneg (cut_nn _ _) (norm_nonneg _)) hc).trans
    (mul_le_of_le_one_left (norm_nonneg _) (cut_le hw.le _))

namespace Tower
variable (h : Tower c C U Q H V Y N K R B w)
include h

theorem small_point (hs : Box S K N) (hx : x ∈ S) (hy : y ∈ S)
    (hf : ∀ t ∈ S, ‖f t.1‖ ≤ 1) (ht : 0 < Ratios.dist x y) (hu : Ratios.dist x y ≤ R) :
    ‖jointTerm Q Y w f x y‖ ≤ 100000*R*(Ratios.dist x y)⁻¹ := by
  have hn := h.np
  have hh := h.yp
  have hq := h.zone.qp
  have hr := h.rp
  have h₁ := hs.snd x hx
  have h₂ := hs.snd y hy
  have hp := hn.trans_le h₁.1
  have hp' := hn.trans_le h₂.1
  let X := |Y*(Ratios.slope x-Ratios.slope y)|
  have he : X*((x.2:ℝ)*y.2) = Y*Ratios.dist x y := by
    unfold X
    rw [abs_mul,abs_of_pos hh,dist_eq_slope (hs.snd_pos hx) (hs.snd_pos hy)]
    ring
  have hx' : 0 < X := pos_of_mul_pos_left (he.symm ▸ mul_pos hh ht) (by positivity)
  have hb : X ≤ Q^2/8 := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hn)).mp
    have hi : N^2 ≤ (x.2:ℝ)*y.2 := by rw [sq];gcongr;exact h₁.1;exact h₂.1
    linarith only [he,mul_le_mul_of_nonneg_left hi hx'.le,h.low,
      mul_le_mul_of_nonneg_left hu hh.le,mul_pos hh hr]
  refine (joint_le h.wpos (hf x hx) (hf y hy)).trans ((full_small h.zone.scale.qb hx' hb).trans ?_)
  rw [← div_eq_mul_inv,div_le_div_iff₀ hx' ht]
  apply (mul_le_mul_iff_of_pos_left hh).mp
  have hi : (x.2:ℝ)*y.2 ≤ 4*N^2 := (mul_le_mul h₁.2 h₂.2 hp'.le (by positivity)).trans_eq (by ring)
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ Q^2*X by positivity)
  linarith only [mul_left_comm Y R X,hi',congrArg (fun t => t*X) h.low,
    congrArg (fun t => Q^2*t) he,show 0 ≤ Q^2*X*N^2 by positivity]

end Tower
end PrimeGaps.Strips
