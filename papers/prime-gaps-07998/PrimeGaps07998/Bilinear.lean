import PrimeGaps07998.OptimalBins

/-! Quantitative two-factor estimate for a paired reciprocal frequency
block. The gain M/U² is valid for all real U satisfying the two size gates. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Real

variable {K R A Y Z M B D U : ℝ} {V : Finset Pair} {a b : ℤ} {P : Pair → ℂ} {W : ℤ → ℂ}

theorem Box.optimized (h : Box V K R) (row : Row A a b) (hm : 0 < M)
    (hy : M^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*M^2) (hlen : Z-Y ≤ M)
    (ha : A ≤ M) (hu : 1 ≤ U)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : ∀ x ∈ V, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖pairedBlock Y Z K W P V a b‖ ≤ 16000*B*D*√(Ratios.optimized K R A U M) := by
  have ha' := zero_lt_one.trans_le row.pos
  have hr := zero_lt_one.trans_le h.r
  have hf := scale_pos hm (zero_lt_one.trans_le h.k) hr ha'
  have hw := width_pos hf ha' hu
  refine (h.paired_normalized row hm hy hyz hz hlen hw (min_le_left _ _) hb hd hp hW).trans ?_
  refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (by positivity)
  rw [mul_pow,sq_sqrt (square_pos h.k hr ha' hf hw).le]
  exact optimized_bound h.k hr ha' ha hu

structure Size (A R U M : ℝ) : Prop where
  one : 1 ≤ U
  first : U^4*A ≤ M
  second : U^6*R^2*A*√A ≤ M^2

theorem Size.le (h : Size A R U M) (ha : 0 < A) :
    A ≤ M := (le_mul_of_one_le_left ha.le (one_le_pow₀ h.one)).trans h.first

theorem Size.optimized_le (h : Size A R U M) (hk : 1 ≤ K) (_ha : 0 < A) (hm : 0 < M) :
    √(optimized K R A U M) ≤ 2 * (M/U^2) * √(1 + log (2*K)) := by
  have hu := h.one
  have hl : 0 ≤ log (2*K) := log_nonneg (by linarith)
  have h1 : M*A ≤ M^2/U^4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.first hm.le]
  have h2 : 2*U^2*R^2*A*√A ≤ 2*(M^2/U^4) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h.second]
  rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity),optimized]
  calc
    _ ≤ (M^2/U^4 + M^2/U^4)*(1+log (2*K)) + 2*(M^2/U^4)*(1+log (2*K)) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right h1 _)
        (by positivity)) (h2.trans ?_)
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hl)
    _ = _ := by ring

theorem bilinear (h : Box V K R) (row : Row A a b) (hm : 0 < M)
    (hy : M^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*M^2) (hlen : Z-Y ≤ M)
    (hs : Size A R U M) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hp : ∀ x ∈ V, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖pairedBlock Y Z K W P V a b‖ ≤ 32000*B*D*(M/U^2)*√(1+log (2*K)) := by
  have ha := zero_lt_one.trans_le row.pos
  refine (h.optimized row hm hy hyz hz hlen (hs.le ha) hs.one hb hd hp hW).trans ?_
  exact (mul_le_mul_of_nonneg_left (hs.optimized_le h.k ha hm)
    (by positivity : 0 ≤ 16000*B*D)).trans_eq (by ring)

end PrimeGaps.Ratios
