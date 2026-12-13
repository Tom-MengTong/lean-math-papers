import PrimeGaps07998.RatioEndpoint

/-! The low-frequency saving is obtained before splitting the two ends.
Identical weights and identical bins are used throughout the interval. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Real

def loss (F M : ℝ) := min 1 (F/M)

variable {K R A Y Z M B D w : ℝ} {U : Finset Pair} {a b : ℤ} {P : Pair → ℂ} {W : ℤ → ℂ}

theorem Box.paired (h : Box U K R) (row : Row A a b) (hm : 0 < M)
    (hy : M^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*M^2) (hlen : Z-Y ≤ M)
    (hw : 0 < w) (hw' : w ≤ 1)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : ∀ x ∈ U, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖raw Z W P U a b - raw Y W P U a b‖ ≤
      16 * loss (scale M K R A) M * (B*D*limit M K R A w) := by
  have hk := h.k
  have hr := h.r
  have ha := row.pos
  have hn := limit_nn M (zero_le_one.trans hk) R A w
  have hb' : 0 ≤ B*D*limit M K R A w := by positivity
  rcases le_total 1 (scale M K R A/M) with hbig|hsmall
  · rw [loss,min_eq_left hbig,mul_one]
    have h1 := h.endpoint row hm (Set.mem_Icc.mpr ⟨hy,hyz.trans hz⟩) hw hw' hb hd hp hW
    have h2 := h.endpoint row hm (Set.mem_Icc.mpr ⟨hy.trans hyz,hz⟩) hw hw' hb hd hp hW
    exact (norm_sub_le _ _).trans (by linarith only [h1,h2,hb'])
  · rw [loss,min_eq_right hsmall]
    have h0 := (convex_Icc Y Z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun X => raw X W P U a b)
      (f':=fun X => turn * raw X (shiftW W) (shiftP P) U a b)
      (fun X _ => (raw_deriv W P U X a b).hasDerivWithinAt)
      (fun X hx => h.derivative row hm (Set.Icc_subset_Icc hy hz hx) hw hw' hb hd hp hW)
      (Set.left_mem_Icc.mpr hyz) (Set.right_mem_Icc.mpr hyz)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hyz)] at h0
    refine h0.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq ?_)
    rw [show scale M K R A/M = K/(A*R)*M by unfold scale;field_simp]
    ring

def pairedBlock (Y Z K : ℝ) (W : ℤ → ℂ) (P : Pair → ℂ) (U : Finset Pair) (a b : ℤ) :=
  (raw Z W P U a b - raw Y W P U a b) / (K:ℂ)

theorem Box.paired_normalized (h : Box U K R) (row : Row A a b) (hm : 0 < M)
    (hy : M^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*M^2) (hlen : Z-Y ≤ M)
    (hw : 0 < w) (hw' : w ≤ 1)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : ∀ x ∈ U, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖pairedBlock Y Z K W P U a b‖ ≤
      16000*B*D*(loss (scale M K R A) M * √(square K R A (scale M K R A) w)) := by
  have hk := zero_lt_one.trans_le h.k
  rw [pairedBlock,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,div_le_iff₀ hk]
  exact (h.paired row hm hy hyz hz hlen hw hw' hb hd hp hW).trans_eq
    (by unfold limit price;ring)

end PrimeGaps.Ratios
