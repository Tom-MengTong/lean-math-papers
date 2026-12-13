import PrimeGaps07998.GridsVE

/-! A single outright bound for the exact cost of two tiled columns.
Every ordered pair is paid even when it has zero overlap. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair

abbrev Mask := ℝ → Finset ℕ

variable {J : ℕ} {a b' d r L : ℝ} {S T : Mask}

def Valid (L a r : ℝ) (S : Mask) :=
  ∀ y : ℝ, a ≤ y → y ≤ r → S y ⊆ ids (cutoff L H)

theorem valid_V (hl : 0 < L) : Valid L 0 b (rangeV L) :=
  fun _ _ hy => range_sub hl hy

theorem valid_E (hl : 0 < L) : Valid L (3/100) (17/100) (rangeE L) :=
  fun _ _ hy => (Esub hl hy).trans (Asub hl)

def pairH (s : Grid J a r) (t : Grid J b' d) (L : ℝ) (S T : Mask) :=
  ∑ i ∈ s.keys, ∑ j ∈ t.keys,
    overlap (s.lo i) (s.hi i) (t.lo j) (t.hi j) 0 * massSum (S (s.lo i) ∩ T (t.lo j)) L

def against (t : Grid J a r) (L y z : ℝ) (X : Finset ℕ) (T : Mask) :=
  ∑ j ∈ t.keys, tile (cutoff L H) L y z (t.lo j) (t.hi j) X (T (t.lo j))

def pairT (s : Grid J a r) (t : Grid J b' d) (L : ℝ) (S T : Mask) :=
  ∑ i ∈ s.keys, against t L (s.lo i) (s.hi i) (S (s.lo i)) T

theorem cost_sum_left {ι : Type} (t : Finset ι) (N : ℕ) (L : ℝ) (f : ι → Column) (g : Column) :
    cost N L (∑ i ∈ t, f i) g = ∑ i ∈ t, cost N L (f i) g := by
  rw [cost.symm,cost_sum_right]
  exact sum_congr rfl fun _ _ => cost.symm _ _ _ _

theorem tile_cost {y z u v : ℝ} {X Y : Finset ℕ} (hL : 100 ≤ L)
    (h : Slice y z) (h' : Slice u v)
    (hs : X ⊆ ids (cutoff L H)) (ht : Y ⊆ ids (cutoff L H)) :
    let K := cutoff L H
    cost (cutoff L β) L (cell L y z X) (cell L u v Y) ≤
      overlap y z u v 0 * massSum (X ∩ Y) L -
      tile K L y z u v X Y - tile K L u v y z Y X + 3716/L := by
  dsimp only
  rw [cost,show (3716:ℝ)/L = 340/L + 2*(1688/L) by ring]
  linarith only [(abs_le.mp (tile_error hL h h' hs ht)).1,
    (abs_le.mp (tile_error hL h' h ht hs)).1,(abs_le.mp (tile_harm hL h h' hs ht)).2]

theorem Grid.cost_upper (s : Grid J a r) (t : Grid J b' d)
    (hL : 100 ≤ L) (hs : Slice a r) (ht : Slice b' d)
    (hS : Valid L a r S) (hT : Valid L b' d T) :
    cost (cutoff L β) L (s.col L S) (t.col L T) ≤ pairH s t L S T -
      pairT s t L S T - pairT t s L T S + s.keys.card*(t.keys.card*(3716/L)) := by
  have he : pairT t s L T S =
      ∑ i ∈ s.keys, ∑ j ∈ t.keys, tile (cutoff L H) L (t.lo j) (t.hi j) (s.lo i) (s.hi i)
        (T (t.lo j)) (S (s.lo i)) := sum_comm
  rw [he,pairT,pairH,Grid.col,Grid.col,cost_sum_left,
    ← sum_sub_distrib,← sum_sub_distrib,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [against,cost_sum_right,← sum_sub_distrib,← sum_sub_distrib,
    ← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨h1,h2,h3⟩ := s.inside i hi
  obtain ⟨h4,h5,h6⟩ := t.inside j hj
  exact tile_cost hL (s.slices hs hi) (t.slices ht hj)
    (hS _ h1 (h2.trans h3)) (hT _ h4 (h5.trans h6))

end PrimeGaps.Mesh
