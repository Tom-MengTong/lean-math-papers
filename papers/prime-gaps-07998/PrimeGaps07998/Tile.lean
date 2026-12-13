import PrimeGaps07998.OrientChange
import PrimeGaps07998.SignedArrival

/-! A pair of actual grid cells with possibly different index masks.
Both target indicators are evaluated at their own left endpoint. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair Radical LocalMass

def tile (K : ℕ) (L y z u v : ℝ) (S T : Finset ℕ) :=
  ∑ p ∈ low K, primeWeight L p * (overlap y z u v (scale L p) * drift K p L S T)

structure Slice (y z : ℝ) : Prop where
  left : 0 ≤ y
  order : y ≤ z
  right : z ≤ b

variable {L y z u v : ℝ} {S T : Finset ℕ}

theorem Slice.window (h : Slice y z) : GoodWindow (c+y) (c+z) :=
  ⟨by linarith only [h.left],by linarith only [h.order],
    by have ht := h.right; unfold b at ht; linarith only [ht]⟩

theorem Slice.width (h : Slice y z) : z-y ≤ 1 := root_span h.left h.right

theorem tile_error (hL : 100 ≤ L) (h : Slice y z) (h' : Slice u v)
    (hs : S ⊆ ids (cutoff L H)) (ht : T ⊆ ids (cutoff L H)) :
    |shift (cutoff L β) L (cell L y z S) (cell L u v T) -
      tile (cutoff L H) L y z u v S T| ≤ 1688/L := by
  let K := cutoff L H
  have hl : 0 < L := by linarith
  have hk : Real.log K ≤ L := cutoff_log hl (by norm_num [H]) (by norm_num [H])
  have he := orient_main hL h.window h'.window (flag_small K S) (flag_small K T)
  dsimp only at he
  rw [flag_whole hs,flag_whole ht] at he
  have hc := charge_err hl (by norm_num : (0:ℝ) ≤ 8)
    (F := fun p => linkWeight L p * clockT K L (c+y) (c+z) (c+u) (c+v) (flag S) (flag T) p)
    (G := fun p => primeWeight L p * (overlap (c+y) (c+z) (c+u) (c+v) (scale L p) *
      drift K p L S T)) (K := K) fun p hp =>
        clock_change hL hk h.window (base_primes _ _ hp) S ht (c+u) (c+v)
  simp only [overlap_center] at hc
  exact (abs_sub_le _ _ _).trans ((add_le_add he hc).trans_eq (by ring))

theorem tile_harm (hL : 100 ≤ L) (h : Slice y z) (h' : Slice u v)
    (hs : S ⊆ ids (cutoff L H)) (ht : T ⊆ ids (cutoff L H)) :
    |harm (cutoff L β) (cell L y z S) (cell L u v T) -
      overlap y z u v 0 * massSum (S ∩ T) L| ≤ 340/L := by
  let K := cutoff L H
  have hl : 0 < L := by linarith
  have ha : 1/2 ≤ max (c+y) (c+u) := h.window.half.trans (le_max_left _ _)
  have hb := le_min (h.window.half.trans h.window.order) (h'.window.half.trans h'.window.order)
  have he := A_band hL ha hb (flag_small K S) (flag_small K T)
  have hd : Pair.diag K L (flag S) (flag T) = massSum (S ∩ T) L := by
    rw [Pair.diag,sum_on_mask ht,massSum,inter_comm,← filter_mem_eq_inter,sum_filter]
    simp only [flag,mul_ite,mul_one,mul_zero]
  dsimp only at he
  unfold K at hd
  rw [flag_whole hs,flag_whole ht,hd] at he
  change |harm (cutoff L β) (win L (c+y) (c+z) (whole S L)) (win L (c+u) (c+v) (whole T L)) - _| ≤ _
  rw [harm_double hl,harm_win hl,
    min_eq_left ((min_le_left _ _).trans h.window.right),
    ← overlap_center c,overlap,sub_zero,sub_zero]
  exact he.trans ((mul_le_mul_of_nonneg_left (errA_upper hl) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

end PrimeGaps.Mesh
