import PrimeGaps07998.Tile

/-! A tagged grid. Concatenating grids is a disjoint sum of their
index types. No labels, repeated values or partial intervals are lost. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset

structure Grid (J : ℕ) (a r : ℝ) where
  I : Type
  keys : Finset I
  lo : I → ℝ
  hi : I → ℝ
  inside : ∀ i ∈ keys, a ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ r
  thin : ∀ i ∈ keys, hi i - lo i ≤ 1/(J:ℝ)
  collapse : ∀ P : ℝ → ℝ, (∑ i ∈ keys, (P (hi i) - P (lo i))) = P r - P a

variable {J : ℕ} {a m r : ℝ}

def regular (hj : 0 < J) (h : Slice a r) : Grid J a r where
  I := ℕ
  keys := range J
  lo := gridpoint a ((r-a)/J)
  hi i := gridpoint a ((r-a)/J) (i+1)
  inside := by
    intro i hi
    let g := gridpoint a ((r-a)/J)
    have hm : Monotone g := gridpoint_mono (div_nonneg (sub_nonneg.mpr h.order)
      (Nat.cast_nonneg _))
    have h0 : g 0 = a := by simp [g,gridpoint]
    exact ⟨h0.ge.trans (hm (Nat.zero_le i)),hm (Nat.le_succ i),
      (hm (mem_range.mp hi)).trans_eq (gridpoint_last hj a r)⟩
  thin := by
    intro i _
    refine le_trans ?_ (div_le_div_of_nonneg_right h.width (Nat.cast_nonneg J))
    exact le_of_eq (by simp [gridpoint]; ring)
  collapse := by
    intro P
    rw [sum_range_sub (fun i => P (gridpoint a ((r-a)/J) i)),gridpoint_last hj]
    simp [gridpoint]

def Grid.join (s : Grid J a m) (t : Grid J m r) (ha : a ≤ m) (hr : m ≤ r) :
    Grid J a r where
  I := s.I ⊕ t.I
  keys := s.keys.disjSum t.keys
  lo := Sum.elim s.lo t.lo
  hi := Sum.elim s.hi t.hi
  inside := by
    rintro (i|i) hi
    · obtain ⟨h1,h2,h3⟩ := s.inside i (inl_mem_disjSum.mp hi)
      exact ⟨h1,h2,h3.trans hr⟩
    · obtain ⟨h1,h2,h3⟩ := t.inside i (inr_mem_disjSum.mp hi)
      exact ⟨ha.trans h1,h2,h3⟩
  thin := by
    rintro (i|i) hi
    · exact s.thin i (inl_mem_disjSum.mp hi)
    · exact t.thin i (inr_mem_disjSum.mp hi)
  collapse := by
    intro P
    rw [sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr,s.collapse,t.collapse]
    ring

def Grid.col (s : Grid J a r) (L : ℝ) (T : ℝ → Finset ℕ) : Column :=
  ∑ i ∈ s.keys, cell L (s.lo i) (s.hi i) (T (s.lo i))

theorem join_col (s : Grid J a m) (t : Grid J m r) (ha : a ≤ m) (hr : m ≤ r)
    (L : ℝ) (T : ℝ → Finset ℕ) :
    (s.join t ha hr).col L T = s.col L T + t.col L T := by
  simp only [Grid.col,Grid.join,sum_disjSum,Sum.elim_inl,Sum.elim_inr]

theorem Grid.width (s : Grid J a r) : (∑ i ∈ s.keys, (s.hi i - s.lo i)) = r-a :=
  s.collapse id

theorem Grid.cover (s : Grid J a r) (har : a ≤ r) {y z : ℝ} (hyz : y ≤ z) (x : ℝ) :
    (∑ i ∈ s.keys, overlap y z (s.lo i) (s.hi i) x) = overlap y z a r x := by
  rw [overlap_clip hyz har]
  refine (sum_congr rfl fun i hi => ?_).trans (s.collapse (fun w => clip y z (w-x)))
  exact overlap_clip hyz (s.inside i hi).2.1 x

theorem Grid.slices (s : Grid J a r) (h : Slice a r) {i : s.I} (hi : i ∈ s.keys) :
    Slice (s.lo i) (s.hi i) :=
  ⟨h.left.trans (s.inside i hi).1,(s.inside i hi).2.1,(s.inside i hi).2.2.trans h.right⟩

end PrimeGaps.Mesh
