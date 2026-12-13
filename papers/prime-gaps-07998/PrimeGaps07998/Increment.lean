import PrimeGaps07998.Kusmin
import PrimeGaps07998.ShortCount

/-! An increasing sequence of first differences. Bound resonant subsets
by spacing and the central interval by the exact telescoping estimate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Finset

def inc (f : ℤ → ℝ) (n : ℤ) := f (n+1) - f n

structure Curve (f : ℤ → ℝ) (a b : ℤ) (l u : ℝ) : Prop where
  pos : 0 < l
  ordered : l ≤ u
  diff : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, i ≤ j →
    l * ((j:ℝ)-i) ≤ inc f j - inc f i ∧ inc f j - inc f i ≤ u * ((j:ℝ)-i)

theorem triangle (S : Finset ℤ) (f : ℤ → ℝ) :
    ‖∑ n ∈ S, e (f n)‖ ≤ (S.card:ℝ) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp

namespace Curve
variable {f : ℤ → ℝ} {a b : ℤ} {l u : ℝ} (h : Curve f a b l u)
include h

theorem growing {i j : ℤ} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) (hle : i ≤ j) :
    inc f i ≤ inc f j :=
  sub_nonneg.mp ((mul_nonneg h.pos.le (sub_nonneg.mpr (Int.cast_le.mpr hle))).trans
    (h.diff i hi j hj hle).1)

theorem few (S : Finset ℤ) (hS : S ⊆ Icc a b) {d : ℝ} (hd : 0 ≤ d)
    (hδ : ∀ i ∈ S, ∀ j ∈ S, inc f j - inc f i ≤ d) :
    ‖∑ n ∈ S, e (f n)‖ ≤ d/l+1 := by
  refine (triangle S f).trans (Lines.Line.integer_diameter _ (div_nonneg hd h.pos.le) ?_)
  intro i hi j hj hij
  exact (le_div_iff₀' h.pos).mpr ((h.diff i (hS hi) j (hS hj) hij).1.trans (hδ i hi j hj))

theorem middle (k : ℤ) (S : Finset ℤ) {d : ℝ} (hd : 0 < d)
    (hs : ∀ n : ℤ, n ∈ S ↔ n ∈ Icc a b ∧ d ≤ step f k n ∧ step f k n ≤ 1-d) :
    ‖∑ n ∈ S, e (f n)‖ ≤ 6/d := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,norm_zero]; positivity
  let i := S.min' he
  let j := S.max' he
  obtain ⟨hi,hlo,_⟩ := (hs i).mp (S.min'_mem he)
  obtain ⟨hj,_,hup⟩ := (hs j).mp (S.max'_mem he)
  have sub : Icc i j ⊆ Icc a b := Icc_subset_Icc (mem_Icc.mp hi).1 (mem_Icc.mp hj).2
  have hh (n : ℤ) (hn : n ∈ Icc i j) : d ≤ step f k n ∧ step f k n ≤ 1-d := by
    have hl := h.growing hi (sub hn) (mem_Icc.mp hn).1
    have hu := h.growing (sub hn) hj (mem_Icc.mp hn).2
    change d ≤ inc f n - k ∧ inc f n - k ≤ 1-d
    change d ≤ inc f i - k at hlo
    change inc f j - k ≤ 1-d at hup
    constructor <;> linarith
  have eS : S = Icc i j := by
    ext n
    exact ⟨fun hn => mem_Icc.mpr ⟨S.min'_le n hn,S.le_max' n hn⟩,
      fun hn => (hs n).mpr ⟨sub hn,hh n hn⟩⟩
  rw [eS]
  refine kusmin f k hd hh fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have h1 := h.growing (i := n) (j := n+1) (sub (mem_Icc.mpr ⟨hl,hu.le⟩))
    (sub (mem_Icc.mpr ⟨by omega,by omega⟩)) (by omega)
  change inc f n - k ≤ inc f (n+1) - k
  linarith

end Curve
end PrimeGaps.Osc
