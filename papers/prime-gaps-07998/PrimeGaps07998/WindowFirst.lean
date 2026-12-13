import PrimeGaps07998.WindowMain
import PrimeGaps07998.WindowLink

/-! The two endpoints in the translated window stay above 1/2. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

variable {L l r t : ℝ} {p K : ℕ} {f g : Column}

structure GoodWindow (l r : ℝ) : Prop where
  left : c ≤ l
  order : l ≤ r
  right : r ≤ β

theorem GoodWindow.length (hw : GoodWindow l r) : r-l ≤ 1 := by
  linarith only [hw.left,hw.right,show β-c ≤ 1 by norm_num [β,c]]

theorem GoodWindow.half (hw : GoodWindow l r) : 1/2 ≤ l :=
  le_trans (by norm_num [c]) hw.left

theorem GoodWindow.shift (hw : GoodWindow l r) {z : ℝ} (hz : z ≤ H) : 1/2 ≤ l-z := by
  linarith only [hw.left,hz,show 1/2 ≤ c-H by norm_num [c,H]]

theorem A_win (hL : 100 ≤ L) (hl : 1/2 ≤ l) (hlr : l ≤ r) (hr : r ≤ t)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |harm (cutoff L t) (R K L f) (win L l r (R K L g)) -
      (r-l) * diag K L f g| ≤ 2 * errA L := by
  intro K
  rw [harm_win (by linarith : 0 < L),min_eq_left hr]
  have h := A_band hL hl (hl.trans hlr) hf hg
  rwa [span,max_eq_left (sub_nonneg.mpr hlr)] at h

def windowTerm (K : ℕ) (L l r : ℝ) (f g : Column) (p : ℕ) :=
  (r-l) * diag K L (jump K p f) (jump K p g) -
    lost l r (scale L p) * diag K L (jump K p f) g

theorem window_term (hL : 100 ≤ L) (hw : GoodWindow l r)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g)
    (hp : p ∈ low (cutoff L H)) :
    let K := cutoff L H
    |link (cutoff L β) p (R K L f) (win L l r (R K L g)) -
      windowTerm K L l r f g p| ≤ 6 * errA L := by
  intro K
  have hl : 0 < L := by linarith
  have h := base_primes _ _ hp
  have hz := (le_cutoff hl h.pos).mp (mem_Icc.mp (mem_filter.mp hp).1).2
  have hj := small_jump h.pos hf
  have ha : 1/2 ≤ min r (β-scale L p) :=
    le_min (hw.half.trans hw.order) (by
      linarith only [hw.shift hz,hw.order,hw.right])
  have h1 := abs_le.mp (A_band hL hw.half ha hj hg)
  have h2 : l - scale L p ≤ r - scale L p := by linarith only [hw.order]
  have h3 : r - scale L p ≤ β - scale L p := by linarith only [hw.right]
  have h4 := abs_le.mp (A_win hL (hw.shift hz) h2 h3 hj hg)
  have h5 := abs_le.mp (A_win hL (hw.shift hz) h2 h3 hj (small_jump h.pos hg))
  have he := window_link hl h (one_ne_zero : (1:ℕ) ≠ 0) l r (cutoff L β) K f g
  rw [pow_one,cutoff_div hl β h.pos] at he
  dsimp only at he
  rw [harm_win hl l r (β - scale L p)] at he
  rw [he,windowTerm,lost]
  unfold K
  apply abs_le.mpr
  constructor <;> linarith only [h1.1,h1.2,h4.1,h4.2,h5.1,h5.2]

end PrimeGaps.Pair
