import PrimeGaps07998.OverlapCost
import PrimeGaps07998.JointBound
import PrimeGaps07998.BlockedPairs

/-! The two windows, in slope and in the long summation variable, are
taken before estimating the signed determinant sum. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Finset Ratios Saddle
open scoped ComplexConjugate

def shifted (w : ℝ) (x : Pair) := w*slope x
def width (w K N : ℝ) := 1+2*K*w/N
def atFreq (f : ℕ → ℂ) (x : Pair) := f x.1
def localMass (S : Finset Pair) (w Y : ℝ) (f : ℕ → ℂ) (q : ℤ) :=
  Overlap.bilinear S (shifted w) (Ratios.wave Y (atFreq f) q)

variable {S : Finset Pair} {w Y Q K N : ℝ} {r s : ℤ}

theorem assemble (hw : 0 < w) (Y Q : ℝ) (f : ℕ → ℂ) (S : Finset Pair) :
    (∑ q ∈ support Q, (tent Q q:ℂ)*localMass S w Y f q) =
      ∑ x ∈ S, ∑ y ∈ S, jointTerm Q Y w f x y := by
  simp only [localMass,Overlap.bilinear,mul_sum,wave_product]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [jointTerm,peak,full,mul_sum,shifted,← mul_sub w,abs_mul,abs_of_pos hw,
    pairPhase,Osc.sample,Osc.reciprocal,atFreq,cut,Saddle.value]
  refine sum_congr rfl fun q _ => ?_
  ring

theorem cells (g : Box S K N) (hw : 0 < w) (Y : ℝ) (f : ℕ → ℂ) (q : ℤ) :
    ‖Ratios.cell Y (atFreq f) S q‖^2 ≤ width w K N * (localMass S w Y f q).re := by
  have hk := g.k
  have hn := g.r
  refine Overlap.cost S (shifted w) _ (by unfold width;positivity) fun x hx => ?_
  unfold shifted width Ratios.slope
  have hp := g.snd_pos hx
  refine ⟨by positivity,?_⟩
  rw [add_comm _ (1:ℝ),add_le_add_iff_left,← mul_div_assoc,div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hn)]
  have he := mul_le_mul (g.fst x hx).2 (g.snd x hx).1 (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left he hw.le]

theorem majorize (h : Row Q r s) (F : ℤ → ℝ) (hf : ∀ q, 0 ≤ F q) :
    (∑ q ∈ Icc r s, F q) ≤ 2 * ∑ q ∈ support Q, tent Q q * F q := by
  have hq := zero_lt_one.trans_le h.pos
  have lo (q) (hq' : q ∈ Icc r s) : Q ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*Q :=
    ⟨h.lo.trans (Int.cast_le.mpr (mem_Icc.mp hq').1),
      (Int.cast_le.mpr (mem_Icc.mp hq').2).trans h.hi⟩
  have hs : Icc r s ⊆ support Q := by
    intro q ht
    obtain ⟨h₁,h₂⟩ := lo q ht
    exact in_support.mpr ⟨by linarith,by linarith⟩
  rw [mul_sum]
  refine le_trans (sum_le_sum (s:=Icc r s) (g:=fun q : ℤ => 2*(tent Q q*F q)) ?_)
    (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => by have := hf q;have := tent_nn Q q;positivity))
  intro q ht
  obtain ⟨h₁,h₂⟩ := lo q ht
  linarith only [mul_le_mul_of_nonneg_right (tent_lower hq h₁ h₂) (hf q)]

end PrimeGaps.Strips
