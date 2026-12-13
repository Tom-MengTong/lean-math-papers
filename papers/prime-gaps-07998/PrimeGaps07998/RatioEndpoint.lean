import PrimeGaps07998.EndpointDeriv
import PrimeGaps07998.PairPrice

/-! A single bound for both endpoints and every point between them.
All weights may be complex. The box U may be an arbitrary subset. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Real

def scale (M K R A : ℝ) := K*M^2/(A*R)
def limit (M K R A w : ℝ) := K*price K R A (scale M K R A) w

variable {K R A X M B D w : ℝ} {U : Finset Pair} {a b : ℤ} {P : Pair → ℂ} {W : ℤ → ℂ}

theorem scale_pos (hm : 0 < M) (hk : 0 < K) (hr : 0 < R) (ha : 0 < A) :
    0 < scale M K R A := by unfold scale;positivity

theorem limit_nn (M : ℝ) (hk : 0 ≤ K) (R A w : ℝ) : 0 ≤ limit M K R A w :=
  mul_nonneg hk (price_nonneg _ _ _ _ _)

theorem choose_gamma (hm : 0 < M) (hk : 0 < K) (hr : 0 < R) (ha : 0 < A)
    (hx : X ∈ Set.Icc (M^2/2) (2*M^2)) :
    ∃ Γ : ℝ, 0 < Γ ∧ |X| = Γ*A*R^2 ∧ scale M K R A / 2 ≤ Γ*(K*R) ∧
      Γ*(K*R) ≤ 2*scale M K R A := by
  have ht : 0 < X := lt_of_lt_of_le (by positivity) hx.1
  refine ⟨X/(A*R^2),by positivity,?_,?_,?_⟩
  · rw [abs_of_pos ht];field_simp
  · unfold scale;field_simp;linarith [hx.1]
  · unfold scale;field_simp;linarith [hx.2]

theorem Box.endpoint (h : Box U K R) (row : Row A a b) (hm : 0 < M)
    (hx : X ∈ Set.Icc (M^2/2) (2*M^2)) (hw : 0 < w) (hw' : w ≤ 1)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : ∀ x ∈ U, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖raw X W P U a b‖ ≤ B*D*limit M K R A w := by
  have hk := zero_lt_one.trans_le h.k
  have hr := zero_lt_one.trans_le h.r
  have ha := zero_lt_one.trans_le row.pos
  have hn := limit_nn M hk.le R A w
  obtain ⟨Γ,hg,hΓ,hl,hu⟩ := choose_gamma hm hk hr ha hx
  have he := total_price h.k hr ha hw (scale_pos hm hk hr ha) hg hl hu
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.raw_bound row hg hΓ hw hw' hp hW).trans ?_
  calc
    _ = (B*D)^2 * ((6*A/w)*total K R A Γ w) := by ring
    _ ≤ _ := by
      rw [mul_pow (B*D)]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem Box.derivative (h : Box U K R) (row : Row A a b) (hm : 0 < M)
    (hx : X ∈ Set.Icc (M^2/2) (2*M^2)) (hw : 0 < w) (hw' : w ≤ 1)
    (hb : 0 ≤ B) (hd : 0 ≤ D) (hp : ∀ x ∈ U, ‖P x‖ ≤ B) (hW : ∀ n ∈ Icc a b, ‖W n‖ ≤ D) :
    ‖turn * raw X (shiftW W) (shiftP P) U a b‖ ≤
      16 * (K/(A*R)) * (B*D*limit M K R A w) := by
  have hk := h.k
  have hr := h.r
  have ha := row.pos
  have he := h.endpoint row hm hx hw hw' (by positivity) (by positivity)
    (h.shift hb hp) (row.shift hd hW)
  rw [norm_mul]
  exact (mul_le_mul turn_bound he (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end PrimeGaps.Ratios
