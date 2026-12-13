import PrimeGaps07998.Quadratic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The degeneracy test for the third derivative in LINES

We eliminate the ratio v/a. This covers a = 0 and the parallel case v = 0
without division. Compactness is used only after proving non-simultaneous
vanishing on the diagonal.
-/
noncomputable section
namespace PrimeGaps.Lines
open Set

def p1 (a b v : ℝ) := (v - a - b) / 2
def q1 (a b v : ℝ) := (a^2 + b^2 - v^2) / 2
def r1 (a b v : ℝ) := v^3 - a^3 - b^3
def P (a b v : ℝ) := (p1 a b v)^3 + 3 * p1 a b v * q1 a b v + r1 a b v
def DP (a b v : ℝ) := 3 * (p1 a b v)^2 * q1 a b v + 3 * (q1 a b v)^2 +
    3 * p1 a b v * r1 a b v + 3 * (a^4 + b^4 - v^4)

theorem diagonal (a v : ℝ) :
    P a a v = 3 / 8 * (v^3 + 2*a*v^2 + 8*a^2*v - 16*a^3) := by
  unfold P p1 q1 r1
  ring

theorem elimination (a v : ℝ) :
    DP a a v + 3 * a * P a a v =
      3 / 8 * v * (a-v) * (3*v^2 + 4*a*v + 8*a^2) := by
  unfold DP P p1 q1 r1
  ring

theorem regular {a v : ℝ} (hv : 1/2 ≤ max |a| |v|) (hp : P a a v = 0) :
    DP a a v ≠ 0 := by
  have h₀ : v ≠ 0 := by
    intro h
    subst v
    have ha : a^3 = 0 := by rw [diagonal] at hp; linarith
    have haa : a = 0 := by by_contra hh; exact pow_ne_zero 3 hh ha
    rw [haa,abs_zero,max_self] at hv
    norm_num at hv
  have h₁ : a-v ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,diagonal] at hp
    exact pow_ne_zero 3 h₀ (show v^3 = 0 by linarith)
  have hz : 0 < 3*v^2 + 4*a*v + 8*a^2 := by
    nlinarith [sq_nonneg (v+2*a),sq_pos_of_ne_zero h₀,sq_nonneg a]
  have he := elimination a v
  rw [hp,mul_zero,add_zero] at he
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₀) h₁) hz.ne'

def defect (x : ℝ × ℝ × ℝ) :=
  |x.1 - x.2.1| + |P x.1 x.2.1 x.2.2| + |DP x.1 x.2.1 x.2.2|

theorem defect_pos {a b v : ℝ} (hv : 1/2 ≤ max |a| |v|) :
    0 < defect (a,b,v) := by
  change 0 < |a-b| + |P a b v| + |DP a b v|
  by_cases hab : a = b
  · subst b
    by_cases h : P a a v = 0
    · exact add_pos_of_nonneg_of_pos (by positivity) (abs_pos.mpr (regular hv h))
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (abs_nonneg _)
        (abs_pos.mpr h)) (abs_nonneg _)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (abs_pos.mpr (sub_ne_zero.mpr hab)) (abs_nonneg _)) (abs_nonneg _)

def box (R : ℝ) := (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R) ∩
  {x : ℝ × ℝ × ℝ | 1/2 ≤ max |x.1| |x.2.2|}

theorem compact_box (R : ℝ) : IsCompact (box R) := by
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le continuous_const (by fun_prop))

theorem transverse (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ a b v : ℝ,
    (a,b,v) ∈ box R → |a-b| ≤ c → |P a b v| ≤ c → c ≤ |DP a b v| := by
  by_cases h : (box R).Nonempty
  · have hd : Continuous defect := by
      unfold defect P DP p1 q1 r1
      fun_prop
    obtain ⟨⟨x,y,z⟩,hm,hmin⟩ := (compact_box R).exists_isMinOn h hd.continuousOn
    have h0 := defect_pos (a := x) (b := y) (v := z) hm.2
    refine ⟨defect (x,y,z) / 3, by positivity, ?_⟩
    intro a b v hx ha hp
    have hi : defect (x,y,z) ≤ |a-b| + |P a b v| + |DP a b v| := hmin hx
    linarith only [hi,ha,hp]
  · exact ⟨1,zero_lt_one,fun a b v hx => (h ⟨(a,b,v),hx⟩).elim⟩

/-- Derivatives of the normalized variables along the actual line. -/
structure Flow (T : ℝ) (a b v : ℝ → ℝ) (x : ℝ) : Prop where
  ha : HasDerivAt a (-(a x)^2 / T) x
  hb : HasDerivAt b (-(b x)^2 / T) x
  hv : HasDerivAt v (-(v x)^2 / T) x

variable {T x : ℝ} {a b v : ℝ → ℝ}

theorem Flow.first (h : Flow T a b v x) :
    HasDerivAt (fun t => p1 (a t) (b t) (v t)) (q1 (a x) (b x) (v x) / T) x := by
  convert ((h.hv.fun_sub h.ha).fun_sub h.hb).div_const 2 using 1
  · rfl
  unfold q1
  ring

theorem Flow.second (h : Flow T a b v x) :
    HasDerivAt (fun t => q1 (a t) (b t) (v t)) (r1 (a x) (b x) (v x) / T) x := by
  convert (((h.ha.fun_pow 2).fun_add (h.hb.fun_pow 2)).fun_sub (h.hv.fun_pow 2)).div_const 2
    using 1
  · rfl
  unfold r1
  norm_num
  ring

theorem Flow.third (h : Flow T a b v x) :
    HasDerivAt (fun t => r1 (a t) (b t) (v t))
      (3 * ((a x)^4 + (b x)^4 - (v x)^4) / T) x := by
  convert ((h.hv.fun_pow 3).fun_sub (h.ha.fun_pow 3)).fun_sub (h.hb.fun_pow 3) using 1
  · rfl
  norm_num
  ring

theorem Flow.polynomial (h : Flow T a b v x) :
    HasDerivAt (fun t => P (a t) (b t) (v t)) (DP (a x) (b x) (v x) / T) x := by
  convert ((h.first.fun_pow 3).fun_add ((h.first.const_mul 3).fun_mul h.second)).fun_add h.third
    using 1
  · rfl
  unfold DP
  norm_num
  ring

end PrimeGaps.Lines
