import PrimeGaps07998.Window

/-!
# The exact difference on one prime-power link

The target window moves by z = log q / L. In particular there are no
large-prime terms on a mixed edge when the first argument is a whole
column. No estimate by a continuous distribution of large primes is used.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical
open scoped ArithmeticFunction

variable {K N p j : ℕ} {L l r : ℝ} {f g : Column}

theorem window_link (hl : 0 < L) (hp : p.Prime) (hj : j ≠ 0) (l r : ℝ)
    (N K : ℕ) (f g : Column) :
    let a := R K L (jump K p f)
    let z := scale L (p^j)
    link N (p^j) (R K L f) (win L l r (R K L g)) =
      harm (N/p^j) a (win L l r (R K L g)) -
      (harm (N/p^j) a (win L (l-z) (r-z) (R K L g)) -
       harm (N/p^j) a (win L (l-z) (r-z) (R K L (jump K p g)))) := by
  intro a z
  rw [link,jump_step hp hj]
  rw [show ∀ q u, step q u = u - run q u from fun _ _ => rfl]
  rw [run_win hl (pow_pos hp.pos j),run_R hp hj,win_sub,harm_diff,harm_diff]

theorem link_abs (hl : 100 ≤ L) (hN : N ≤ cutoff L 1) (hK : K ≤ cutoff L 1)
    (hf : Small K f) (hg : Small K g) (hp : p.Prime) (hj : j ≠ 0) (l r : ℝ) :
    |link N (p^j) (R K L f) (win L l r (R K L g))| ≤ 30 := by
  have ha (v : Column) (hv : Small K v) (l r : ℝ) :
      |harm (N/p^j) (R K L (jump K p f)) (win L l r (R K L v))| ≤ 10 :=
    (abs_sum_le_sum_abs _ _).trans (win_bound hl ((Nat.div_le_self N _).trans hN) hK
      (small_jump hp.pos hf) hv l r)
  rw [window_link (by linarith : 0 < L) hp hj]
  refine (abs_sub _ _).trans ((add_le_add (ha g hg _ _) ((abs_sub _ _).trans
    (add_le_add (ha g hg _ _) (ha _ (small_jump hp.pos hg) _ _)))).trans ?_)
  norm_num

/-- A uniform way to remove higher powers, also used for pairs of moving columns. -/
theorem first_powers (hl : 0 < L) (hK : K ≤ N) {F : Column} {C : ℝ}
    (hC : 0 ≤ C) (hz : ∀ p ∈ low N, K < p → F p = 0)
    (hpw : ∀ p j : ℕ, p.Prime → j ≠ 0 → |F (p^j)| ≤ C) :
    |(∑ q ∈ ids N, linkWeight L q * F q) -
     (∑ p ∈ low K, linkWeight L p * F p)| ≤ C * (36/L) := by
  let G := fun q => linkWeight L q * F q
  have hs : low K ⊆ low N := filter_subset_filter _ (Icc_subset_Icc_right hK)
  have he : ∑ p ∈ low K, G p = ∑ p ∈ low N, G p := by
    refine sum_subset hs fun p hp hm => ?_
    have ht := base_primes _ _ hp
    exact mul_eq_zero_of_right _ (hz _ hp (lt_of_not_ge fun h =>
      hm (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.one_le,h⟩,ht⟩)))
  have ee : (∑ q ∈ ids N, G q) - ∑ p ∈ low K, G p =
      ∑ q ∈ ids N with ¬q.Prime, G q := by
    rw [he,sub_eq_iff_eq_add,add_comm]
    exact (sum_filter_add_sum_filter_not (ids N) Nat.Prime G).symm
  rw [ee]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ ids N with ¬q.Prime, C * linkWeight L q := by
      refine sum_le_sum fun q _ => ?_
      by_cases hz : Λ q = 0
      · simp [G,linkWeight,hz]
      obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz)
      unfold G
      rw [abs_mul,abs_of_nonneg (linkWeight_nonneg hl.le _),mul_comm]
      exact mul_le_mul_of_nonneg_right (hpw p j hp hj.ne') (linkWeight_nonneg hl.le _)
    _ ≤ _ := by
      rw [← mul_sum]
      unfold linkWeight
      simp only [← sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (nonprime_weight N) hl.le) hC

theorem window_powers (hl : 100 ≤ L) (hN : N ≤ cutoff L 1) (hK : K ≤ N)
    (hf : Small K f) (hg : Small K g) (l r : ℝ) :
    |edge N L (R K L f) (win L l r (R K L g)) -
      ∑ p ∈ low K, linkWeight L p * link N p (R K L f) (win L l r (R K L g))| ≤
      30 * (36/L) := by
  rw [rearrange]
  refine first_powers (by linarith) hK (by norm_num) ?_ fun p j hp hj =>
    link_abs hl hN (hK.trans hN) hf hg hp hj l r
  intro p hp he
  have hh := jump_step (base_primes _ _ hp) (show 1 ≠ (0:ℕ) by decide) K L f
  rw [pow_one,jump_zero he] at hh
  simp [link,hh,harm]

end PrimeGaps.Pair
