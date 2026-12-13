import PrimeGaps07998.RatioBuckets
import PrimeGaps07998.Reciprocal

/-! The reciprocal kernel following Cauchy in the long variable A. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Osc Real

structure Row (A : ℝ) (a b : ℤ) : Prop where
  pos : 1 ≤ A
  lo : A ≤ a
  hi : (b:ℝ) ≤ 2*A
  order : a ≤ b

variable {K R A X Γ : ℝ} {U : Finset Pair} {x y : Pair} {a b : ℤ}

theorem Row.card (h : Row A a b) : ((Icc a b).card:ℝ) ≤ 2*A := by
  have he : ((Icc a b).card:ℝ) = (b:ℝ)-a+1 := by simpa [pad] using pad_card h.order 0
  linarith [h.pos,h.lo,h.hi]

def pairPhase (X : ℝ) (x y : Pair) := X*(slope x - slope y)
def pairCost (X : ℝ) (a b : ℤ) (x y : Pair) :=
  ‖Osc.segment (sample (reciprocal (pairPhase X x y))) a b‖

theorem Row.trivial (h : Row A a b) (X : ℝ) (x y : Pair) :
    pairCost X a b x y ≤ 2*A := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_e,sum_const,nsmul_eq_mul,mul_one] using
    (show (∑ _n ∈ Icc a b, (1:ℝ)) ≤ 2*A by simpa using h.card)

theorem Box.phase_size (h : Box U K R) (hA : 0 < A) (hΓ : |X| = Γ*A*R^2)
    (hx : x ∈ U) (hy : y ∈ U) :
    Γ*dist x y/4 ≤ |pairPhase X x y|/A ∧ |pairPhase X x y|/A ≤ Γ*dist x y := by
  have hr := h.r
  have hn : 0 ≤ Γ := by
    have he : Γ = |X|/(A*R^2) := by rw [hΓ]; field_simp
    rw [he];positivity
  have hm : |pairPhase X x y|/A = Γ*|slope x - slope y| * R^2 := by
    rw [pairPhase,abs_mul,hΓ];field_simp
  rw [hm,dist_eq_slope (h.snd_pos hx) (h.snd_pos hy)]
  have h1 : R*R ≤ (x.2:ℝ)*y.2 := mul_le_mul (h.snd _ hx).1 (h.snd _ hy).1
    (by positivity) (by positivity)
  have h2 : (x.2:ℝ)*y.2 ≤ (2*R)*(2*R) := mul_le_mul (h.snd _ hx).2 (h.snd _ hy).2
    (by positivity) (by positivity)
  have hp : 0 ≤ Γ*|slope x-slope y| := by positivity
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 hp,mul_le_mul_of_nonneg_left h2 hp]

theorem Box.pair_bound (h : Box U K R) (hr : Row A a b) (hg : 0 < Γ)
    (hΓ : |X| = Γ*A*R^2) (hx : x ∈ U) (hy : y ∈ U) (hd : 0 < dist x y) :
    pairCost X a b x y ≤ 480 * √Γ * √(dist x y) +
      (240*A/√Γ) * (1/√(dist x y)) := by
  have ha := zero_lt_one.trans_le hr.pos
  obtain ⟨hl,hu⟩ := h.phase_size ha hΓ hx hy
  have hh : 0 < |pairPhase X x y|/A := lt_of_lt_of_le (by positivity) hl
  have hn := abs_pos.mp ((div_pos_iff_of_pos_right ha).mp hh)
  have ha' : (b:ℝ)+1 ≤ 4*A := by linarith [hr.hi,hr.pos]
  refine (reciprocal_second hn ha hr.lo ha' hr.order).trans ?_
  refine add_le_add ?_ ?_
  · rw [mul_assoc,← sqrt_mul hg.le]
    gcongr
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt hl)).trans_eq ?_
    have hs : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
    rw [sqrt_div (by positivity),sqrt_mul hg.le,hs]
    field_simp
    ring

end PrimeGaps.Ratios
