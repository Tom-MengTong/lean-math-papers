import PrimeGaps07998.Rows

/-! One simultaneous application of (A) to all first-power jumps.
The prefactor is summed before estimating the total error. -/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical
open scoped ArithmeticFunction

def errA (L : ℝ) := 8 * Real.exp (-0.089*L) + 74/L
def edgeMain (K : ℕ) (L t : ℝ) (f g : Column) :=
  ∑ p ∈ low K, linkWeight L p * main K L (t-scale L p) (jump K p f) (jump K p g)

variable {K p : ℕ} {L t : ℝ} {f g : Column}

theorem cutoff_div (hl : 0 < L) (t : ℝ) (hp : 0 < p) :
    cutoff L t / p = cutoff L (t-scale L p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [cutoff,cutoff,scale,sub_mul,div_mul_cancel₀ _ hl.ne',Real.exp_sub,
    Real.exp_log hp',Nat.floor_div_natCast]

theorem total_prime (hL : 100 ≤ L) :
    ∑ p ∈ low (cutoff L H), linkWeight L p ≤ 1 := by
  have hl : 0 < L := by linarith
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => linkWeight_nonneg hl.le _)).trans ?_
  refine (density_cutoff hl (show 0 ≤ H by norm_num [H])).2.trans ?_
  have h : (7:ℝ)/L ≤ 7/100 := by gcongr
  norm_num [H]; linarith

theorem edge_first (hL : 100 ≤ L) (ht : 1/2 + H ≤ t)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    let N := cutoff L t
    |(∑ p ∈ low K, linkWeight L p * link N p (R K L f) (R K L g)) -
      edgeMain K L t f g| ≤ errA L := by
  intro K N
  have hl : 0 < L := by linarith
  rw [edgeMain,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ low K, linkWeight L p * errA L := by
      refine sum_le_sum fun p hp => ?_
      have h := base_primes K _ hp
      have hz : scale L p ≤ H := (le_cutoff hl h.pos).mp (mem_Icc.mp (mem_filter.mp hp).1).2
      have hwt := linkWeight_nonneg hl.le p
      rw [← mul_sub,abs_mul,abs_of_nonneg hwt,prime_link h]
      unfold N
      rw [cutoff_div hl t h.pos]
      exact mul_le_mul_of_nonneg_left (A hL (by linarith : 1/2 ≤ t-scale L p)
        (small_jump h.pos hf) (small_jump h.pos hg)) hwt
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by unfold errA; positivity) (total_prime hL)

theorem edge_cost (hL : 100 ≤ L) (ht : 1/2 + H ≤ t) (ht' : t ≤ 1)
    (hf : Small (cutoff L H) f) (hg : Small (cutoff L H) g) :
    let K := cutoff L H
    let N := cutoff L t
    |cost N L (R K L f) (R K L g) -
      (edgeMain K L t f g + (1-t)*main K L t f g)| ≤ 420/L + 2*errA L := by
  intro K N
  have hl : 0 < L := by linarith
  have hn : K ≤ N := cutoff_mono hl.le (by linarith : H ≤ t)
  have hu : N ≤ cutoff L 1 := cutoff_mono hl.le ht'
  let a := R K L f
  let b := R K L g
  have hr : |cost N L a b - (edge N L a b + (1-t)*harm N a b)| ≤ 60/L :=
    cost_rows hL ht' (hn.trans hu) hf hg
  have he : |edge N L a b - edgeMain K L t f g| ≤ 360/L + errA L :=
    (abs_sub_le _ _ _).trans (add_le_add (prime_edge hL hn hu hf hg) (edge_first hL ht hf hg))
  have ha : |harm N a b - main K L t f g| ≤ errA L :=
    A hL (by norm_num [H] at ht; linarith : 1/2 ≤ t) hf hg
  have hw : |(1-t)*(harm N a b-main K L t f g)| ≤ errA L := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num [H] at ht; linarith)).trans ha
  rw [abs_le] at hr he hw ⊢
  change -(420/L+2*errA L) ≤ cost N L a b - _ ∧ cost N L a b - _ ≤ _
  rw [show (420:ℝ)/L = 60/L + 360/L by ring]
  constructor
  · linarith only [hr.1,he.1,hw.1]
  · linarith only [hr.2,he.2,hw.2]

end PrimeGaps.Pair
