import PrimeGaps07998.Overlap
import PrimeGaps07998.WindowB

/-! The first-power transfer for two cells. This uses a single orbit
of p at a time, including the non-unit branch of the displaced column. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Mesh Radical

variable {K p : ℕ} {L l r u v : ℝ} {f g : Column}

def clockT (K : ℕ) (L l r u v : ℝ) (f g : Column) (p : ℕ) :=
  Mesh.overlap l r u v (scale L p) * (diag K L f g - diag K L f (jump K p g))

theorem orient_first (hL : 100 ≤ L) (h1 : GoodWindow l r) (h2 : GoodWindow u v)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g)
    (hp : p ∈ low (cutoff L H)) :
    let K := cutoff L H
    |orient (cutoff L β) p (win L l r (R K L f)) (win L u v (R K L g)) -
      clockT K L l r u v f g p| ≤ 4*errA L := by
  intro K
  have hl : 0 < L := by linarith
  have h := base_primes K _ hp
  have hz : scale L p ≤ H := (le_cutoff hl h.pos).mp (mem_Icc.mp (mem_filter.mp hp).1).2
  have ha : 1/2 ≤ max l (u-scale L p) := h1.half.trans (le_max_left _ _)
  have hb : 1/2 ≤ min r (v-scale L p) := le_min (h1.half.trans h1.order)
    (by linarith only [h2.shift hz,h2.order])
  have hc : min r (v-scale L p) ≤ β-scale L p :=
    (min_le_right _ _).trans (by linarith only [h2.right])
  have h3 := abs_le.mp (A_band hL ha hb hf hg)
  have h4 := abs_le.mp (A_band hL ha hb hf (small_jump h.pos hg))
  have he := orient_power hl h (one_ne_zero : (1:ℕ) ≠ 0) (cutoff L β) K l r u v f g
  dsimp only at he
  rw [pow_one,cutoff_div hl β h.pos,harm_win hl,harm_win hl,min_eq_left hc] at he
  rw [he,clockT,Mesh.overlap]
  unfold K
  exact abs_le.mpr ⟨by linarith only [h3.1,h4.2],by linarith only [h3.2,h4.1]⟩

theorem orient_main (hL : 100 ≤ L) (h1 : GoodWindow l r) (h2 : GoodWindow u v)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |shift (cutoff L β) L (win L l r (R K L f)) (win L u v (R K L g)) -
      ∑ p ∈ low K, linkWeight L p * clockT K L l r u v f g p| ≤ 1400/L := by
  intro K
  have hl : 0 < L := by linarith
  have hn : cutoff L β ≤ cutoff L 1 := cutoff_mono hl.le (by norm_num [β])
  have hk : K ≤ cutoff L β := cutoff_mono hl.le (by norm_num [H,β])
  let G := fun q => orient (cutoff L β) q (win L l r (R K L f)) (win L u v (R K L g))
  have he := first_powers hl hk (F := G) (by norm_num : 0 ≤ (20:ℝ))
    (fun _ _ hh => orient_high hl h1 hh _ _) (fun _ _ hh hj => orient_abs hL hn hk hf hg hh hj l r u v)
  have hh := link_err hL (show (0:ℝ) ≤ 4*errA L by unfold errA; positivity)
    (F := G) (G := clockT K L l r u v f g) (fun _ hp => orient_first hL h1 h2 hf hg hp)
  rw [shift_rows]
  refine (abs_sub_le _ _ _).trans ((add_le_add he hh).trans ?_)
  rw [show (1400:ℝ)/L = 20 * (36/L) + 4*(170/L) by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (errA_upper hl) (by norm_num)) _

end PrimeGaps.Pair
