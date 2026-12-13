import PrimeGaps07998.DerivativeTest
import PrimeGaps07998.PaddedShift

/-! A single difference shifts both ends. The slope hypothesis is only
used between x and x+k, inside the original interval. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset

def diff (F : ℝ → ℝ) (t x : ℝ) := F (x+t) - F x

def Along (F g : ℝ → ℝ) (A B : ℝ) := ∀ x ∈ Set.Icc A B, HasDerivAt F (g x) x

theorem Along.translate {F g : ℝ → ℝ} {A B t : ℝ} (h : Along F g A B) (ht : 0 ≤ t) :
    Along (diff F t) (diff g t) A (B-t) := by
  intro x hx
  have h1 := (h (x+t) ⟨by linarith [hx.1],by linarith [hx.2]⟩).comp x
    ((hasDerivAt_id' x).add_const t)
  have h2 := h x ⟨hx.1,by linarith [hx.2]⟩
  unfold diff
  simpa only [Function.comp_def,mul_one] using h1.fun_sub h2

theorem Along.slopes {F g : ℝ → ℝ} {A B l u t : ℝ} (h : Along F g A B) (ht : 0 ≤ t)
    (hg : Slopes g A B l u) : Slopes (diff F t) A (B-t) (l*t) (u*t) := by
  intro x hx
  refine ⟨diff g t x,h.translate ht x hx,?_⟩
  have he := hg.between hx.1 (show x+t ≤ B by linarith [hx.2]) (by linarith)
  rwa [add_sub_cancel_left] at he

theorem gap_estimate {F g q : ℝ → ℝ} {a b : ℤ} {l u : ℝ} {k : ℕ}
    (hab : a ≤ b) (hl : 0 < l) (hu : l ≤ u) (hk : 0 < k)
    (hF : Along F g a ((b:ℝ)+1)) (hg : Along g q a ((b:ℝ)+1))
    (hq : Slopes q a ((b:ℝ)+1) l u) :
    ‖segment (gap (sample F) k) a (b-k)‖ ≤
      (u*k*((b:ℝ)-a+1)+2) * (10 / Real.sqrt (l*k)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu' := hl.trans_le hu
  have ha : 0 < (b:ℝ)-a+1 := by linarith [Int.cast_le (R:=ℝ) |>.mpr hab]
  by_cases hk'' : a ≤ b-(k:ℤ)
  · have h1 := hF.translate hk'.le
    have h2 := hg.slopes hk'.le hq
    have he : (b:ℝ)+1-k = ((b-(k:ℤ):ℤ):ℝ)+1 := by push_cast; ring
    rw [he] at h1 h2
    have hh := derivative_second hk'' (mul_pos hl hk') (mul_le_mul_of_nonneg_right hu hk'.le) h1 h2
    rw [show gap (sample F) k = sample (diff F k) by
      ext n; simp only [gap,sample,diff,Int.cast_add,Int.cast_natCast]]
    refine hh.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left
      (by linarith) (by positivity)) 2) (by positivity)
  · rw [segment,Icc_eq_empty_of_lt (lt_of_not_ge hk''),sum_empty,norm_zero]
    positivity

end PrimeGaps.Osc
