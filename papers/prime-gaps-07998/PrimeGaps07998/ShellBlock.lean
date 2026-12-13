import PrimeGaps07998.ShellMasks

/-! For a dyadic prefix block, truncate the second side by the true product cap. The discarded entries vanish identically before taking absolute values. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

open Masks

def suffix (L : ℝ) (a : ℕ) := (Icc 1 (axis L)).filter fun s => a*s ≤ ceiling L
def blockPrice (L : ℝ) := B L * B L * (bits L * (bits L * price L + bits L * price L))

theorem block_pos (L : ℝ) : 0 ≤ blockPrice L := by
  have hp := price_pos L
  have hb := bp L
  unfold blockPrice
  positivity

theorem block_tags (hl : 0 ≤ L) (ha : 0 < a) (hb : b < 2*a) (hc : b ≤ axis L) :
    Tags L β (Icc a b) (suffix L a) := by
  have hs := range_support (r:=17/100) hl (by norm_num)
  have hu : Icc a b ⊆ rangeV L (17/100) := Icc_subset_Icc ha hc
  have hv : suffix L a ⊆ rangeV L (17/100) := filter_subset ..
  refine ⟨⟨fun _ hr => hs.positive _ (hu hr),fun _ hr => hs.bounded _ (hu hr)⟩,
    ⟨fun _ hr => hs.positive _ (hv hr),fun _ hr => hs.bounded _ (hv hr)⟩,?_⟩
  intro r hr s ht
  refine .shell rfl (axis_size (mem_Icc.mp (hu hr)).2) (axis_size (mem_Icc.mp (hv ht)).2) ?_
  have he : r*s ≤ 2*ceiling L := by
    refine (Nat.mul_le_mul_right s ((mem_Icc.mp hr).2.trans hb.le)).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (mem_filter.mp ht).2
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (pos _ _).le) (by norm_num)

theorem trim_block (hz : 0 < l) (K : ℕ → ℕ → ℝ) :
    pair (Icc a b) (Icc 1 (axis L)) (ordered L l K) (frontWeight L l) (backWeight L l) =
    pair (Icc a b) (suffix L a) (ordered L l K) (frontWeight L l) (backWeight L l) := by
  refine sum_congr rfl fun r hr => Eq.symm (sum_subset (filter_subset ..) ?_)
  intro s hs hout
  have hu : ceiling L < a*s := lt_of_not_ge (fun e => hout (mem_filter.mpr ⟨hs,e⟩))
  have he : ceiling L < r*(s*l) := by
    rw [← mul_assoc]
    exact hu.trans_le ((Nat.mul_le_mul_right s (mem_Icc.mp hr).1).trans
      (Nat.le_mul_of_pos_right _ hz))
  simp [ordered,gate,mem_Ioc,he.not_ge]

theorem dyad_bound (h : Ready L c C) (be : Regime L y z (exp (β*L))) (hl : 0 < l)
    (ha : 0 < a) (hb : b < 2*a) (hc : b ≤ axis L) :
    |pair (Icc a b) (Icc 1 (axis L)) (ordered L l (form L β y z))
      (frontWeight L l) (backWeight L l)| ≤ blockPrice L := by
  rw [trim_block hl]
  have hu : (Icc a b).card < 2^bits L := by
    apply h.bits_card
    have hd : (Icc a b).card ≤ axis L := by rw [Nat.card_Icc];omega
    exact (Nat.cast_le.mpr hd).trans
      ((axis_size (le_refl _)).trans (pmono h.lp.le (by norm_num)))
  have g := block_tags h.lp.le ha hb hc
  have hm := mask_bound (g.bound h be) hu g.r.positive l
  refine scaled_pair hm (bp L) (bp L) ?_ ?_
  · intro r hr
    unfold frontWeight;split
    · exact weight_le h (Icc_subset_Icc ha hc hr)
    simpa using (bp L).le
  intro s hs
  unfold backWeight;split
  · exact weight_le h (mem_filter.mp hs).1
  simpa using (bp L).le

end PrimeGaps.HB
