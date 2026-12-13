import PrimeGaps07998.WindowRows
import PrimeGaps07998.ChangeMeasure

/-!
# One whole column against one actual window (CROSS, formula B)

We work on the original edge form. Only p ≤ K can see the whole column.
The two translated target terms are subtracted before changing measure.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical LocalMass

def mainB (K : ℕ) (L l r : ℝ) (f g : Column) :=
  (r-l) * tilted K L f g -
    ∑ p ∈ low K, lost l r (scale L p) *
      (primeWeight L p * diag K L (liftPrime K p f) g)

variable {L l r : ℝ} {f g : Column}

theorem term_total (K : ℕ) (L l r : ℝ) (f g : Column) :
    (∑ p ∈ low K, linkWeight L p * windowTerm K L l r f g p) +
      (1-β) * ((r-l) * diag K L f g) =
    (r-l) * tilted K L f g -
      ∑ p ∈ low K, lost l r (scale L p) *
        (linkWeight L p * diag K L (jump K p f) g) := by
  have he : (∑ p ∈ low K, linkWeight L p * windowTerm K L l r f g p) =
      (r-l) * (logDiag K L f g / L) -
        ∑ p ∈ low K, lost l r (scale L p) *
          (linkWeight L p * diag K L (jump K p f) g) := by
    rw [← jump_total,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold windowTerm; ring
  rw [he,tilted_eq]
  ring

theorem window_change (hL : 100 ≤ L) (hw : GoodWindow l r)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |(∑ p ∈ low K, linkWeight L p * windowTerm K L l r f g p) +
      (1-β) * ((r-l) * diag K L f g) - mainB K L l r f g| ≤ 4*36/L := by
  intro K
  have hl : 0 < L := by linarith
  have hk : Real.log K ≤ L := cutoff_log hl (by norm_num [H]) (by norm_num [H])
  rw [term_total,mainB,sub_sub_sub_cancel_left,abs_sub_comm]
  apply charge_err hl (by norm_num)
  intro p hp
  rw [← mul_sub,abs_mul,abs_of_nonneg (lost_nonneg hw.order _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((lost_le _ _ _).trans hw.length)).trans ?_
  exact lift_change hL hf hg hk (base_primes K _ hp)

theorem errA_upper (hl : 0 < L) : errA L ≤ 170/L := by
  rw [errA,show (170:ℝ)/L = 8*(12/L)+74/L by ring]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (decay hl) (by norm_num)) _

theorem B (hL : 100 ≤ L) (hw : GoodWindow l r)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    |cost (cutoff L β) L (R K L f) (win L l r (R K L g)) -
      mainB K L l r f g| ≤ 2644/L := by
  intro K
  have hl : 0 < L := by linarith
  have hn : cutoff L β ≤ cutoff L 1 := cutoff_mono hl.le (by norm_num [β])
  have hk : K ≤ cutoff L β := cutoff_mono hl.le (by norm_num [H,β])
  have h1 := abs_le.mp (window_rows hL hw hf hg)
  have h2 := abs_le.mp (window_powers hL hn hk hf hg l r)
  have h3 := abs_le.mp (link_err hL (by unfold errA; positivity : (0:ℝ) ≤ 6 * errA L)
    (F := fun p => link (cutoff L β) p (R K L f) (win L l r (R K L g)))
    (G := windowTerm K L l r f g) (fun _ hp => window_term hL hw hf hg hp))
  have h4 := abs_le.mp (window_change hL hw hf hg)
  have ht : (2644:ℝ)/L = (60/L + 2*(170/L)) + 30*(36/L) + 6*(170/L) + 4*36/L := by ring
  dsimp only [K] at *
  apply abs_le.mpr
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,ht,errA_upper hl]

end PrimeGaps.Pair
