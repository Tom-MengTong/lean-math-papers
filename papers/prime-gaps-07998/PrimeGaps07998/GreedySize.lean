import PrimeGaps07998.Greedy

/-! Size and order of the two factors. The switch depends on exact
partial heights. No prime height is rounded for this argument. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset
variable {P A B : Finset ℕ} {L : ℝ} {p q : ℕ}

theorem before_join (A B : Finset ℕ) (p : ℕ) :
    before (A ∪ B) p = before A p ∪ before B p := filter_union _ _ _

theorem prefix_disjoint (h : Disjoint A B) (p : ℕ) : Disjoint (before A p) (before B p) :=
  h.mono (before_sub _ _) (before_sub _ _)

theorem Active.budget (h : Active L A B) (hl : 0 ≤ L)
    (hg : Good true (scale L) (A ∪ B)) :
    level A ≤ 0.993*L ∧ level B ≤ 0.250*L := by
  constructor
  · rcases A.eq_empty_or_nonempty with rfl|hn
    · rw [show level ∅ = 0 by simp [level]]; positivity
    have hp := min'_mem A hn
    have he := prefix_bound hg (mem_union_left _ hp)
    rw [before_join,level_join (prefix_disjoint h.sep _)] at he
    rw [last_price hp (fun _ ht => min'_le _ _ ht)]
    have hr := h.drop _ hp
    unfold takeRight fits at hr
    unfold scale at he
    rcases not_and_or.mp hr with ht|ht <;> linarith only [ht,he,hl,cost_pos (A.min' hn)]
  · rcases B.eq_empty_or_nonempty with rfl|hn
    · rw [show level ∅ = 0 by simp [level]]; positivity
    have hp := min'_mem B hn
    rw [last_price hp (fun _ ht => min'_le _ _ ht)]
    exact (h.keep _ hp).2

def large (L : ℝ) (P : Finset ℕ) := P.filter fun p => 0.001*L < Height.cost p
def tiny (L : ℝ) (P : Finset ℕ) := P.filter fun p => Height.cost p ≤ 0.001*L

theorem large_mem : p ∈ large L P ↔ p ∈ P ∧ 0.001*L < Height.cost p := mem_filter
theorem tiny_mem : p ∈ tiny L P ↔ p ∈ P ∧ Height.cost p ≤ 0.001*L := mem_filter

theorem large_count (hl : 0 < L) (hp : level P ≤ scale L) :
    (large L P).card ≤ 1242 := by
  have hh : (large L P).card * (0.001*L) ≤ level (large L P) := by
    have hu := sum_le_sum (s:=large L P) (f:=fun _ => 0.001*L)
      (g:=Height.cost) fun _ ht => (large_mem.mp ht).2.le
    simpa only [sum_const,nsmul_eq_mul,level] using hu
  have h := hh.trans ((level_mono (filter_subset _ _)).trans hp)
  have hc : ((large L P).card:ℝ) ≤ 1242 := by
    apply le_of_mul_le_mul_right _ hl
    unfold scale at h
    linarith
  exact_mod_cast hc

theorem large_above (hp : 0.001*L < Height.cost p) (P : Finset ℕ) :
    before P p = before (large L P) p := by
  ext q
  simp only [mem_before,large_mem]
  exact ⟨fun h => ⟨⟨h.1,hp.trans_le (cost_mono h.2.le)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem Active.tiny_price (h : Active L A B) (hp : p ∈ tiny L A) :
    0.249*L ≤ level (before B p) := by
  by_contra! ht
  obtain ⟨ha,hp⟩ := tiny_mem.mp hp
  exact h.drop p ha ⟨ht,by linarith⟩

theorem Active.tiny_first (h : Active L A B) (hp : p ∈ tiny L A) (hq : q ∈ B) : p < q := by
  by_contra! he
  have hs := level_mono (before_antitone B he)
  exact (h.keep q hq).1.not_ge ((h.tiny_price hp).trans hs)

theorem Active.tiny_left (h : Active L A B) (hp : p ∈ tiny L A) :
    before B p = B :=
  Subset.antisymm (before_sub _ _) (fun _ ht => mem_before.mpr ⟨ht,h.tiny_first hp ht⟩)

theorem Active.tiny_right (h : Active L A B) (hp : p ∈ tiny L B) :
    before A p = large L A := by
  ext q
  rw [mem_before,large_mem]
  obtain ⟨hb,hc⟩ := tiny_mem.mp hp
  constructor
  · intro hq
    refine ⟨hq.1,lt_of_not_ge fun hn => ?_⟩
    exact hq.2.not_ge (h.tiny_first (tiny_mem.mpr ⟨hq.1,hn⟩) hb).le
  · intro hq
    exact ⟨hq.1,lt_of_not_ge fun hn => hq.2.not_ge ((cost_mono hn).trans hc)⟩

end PrimeGaps.Rosser
