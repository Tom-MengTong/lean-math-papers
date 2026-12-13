import PrimeGaps07998.Sieve

/-!
# The actual shell and its one-prime neighbours

The injection (k,p) ↦ (k*p,p) retains the prime. Its codomain contains
every divisor of the target, including all higher prime powers. We
charge only nonnegative omitted terms to get S ≤ X_W, with constant 1.
-/

noncomputable section
open Finset
open scoped ArithmeticFunction
namespace PrimeGaps

def shellSet (K : ℕ) (L : ℝ) : Finset ℕ :=
  (Icc 1 K).filter fun k =>
    1 / 5 < scale L k ∧ scale L k ≤ H ∧
      ∀ p ∈ k.primeFactors, scale L p ≤ 17 / 100

def oneStep (K : ℕ) (L : ℝ) : Finset (ℕ × ℕ) :=
  (Icc 1 K ×ˢ Icc 1 K).filter fun t =>
    scale L t.1 ≤ b ∧ Nat.Prime t.2 ∧ ¬ t.2 ∣ t.1 ∧ t.1 * t.2 ∈ shellSet K L

def tally (L : ℝ) (s : Finset (ℕ × ℕ)) : ℝ :=
  ∑ t ∈ s, mass L t.1 * primeWeight L t.2

def firstMoment (L : ℝ) (W : Finset ℕ) : ℝ :=
  ∑ n ∈ W, mass L n * scale L n

private def tag (a : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨a.1 * a.2, a.2⟩

private theorem tag_inj {s : Finset (ℕ × ℕ)} (hs : ∀ t ∈ s, Nat.Prime t.2) :
    Set.InjOn tag ↑s := by
  rintro ⟨k, p⟩ h ⟨l, q⟩ _ e
  have ep : p = q := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) e
  subst q
  have hmul : k * p = l * p := congrArg Sigma.fst e
  exact Prod.ext (Nat.mul_right_cancel (hs _ h).pos hmul) rfl

theorem tally_le_firstMoment {L : ℝ} (hL : 0 < L) {s : Finset (ℕ × ℕ)}
    {W : Finset ℕ} (hs : ∀ t ∈ s, Nat.Prime t.2 ∧ ¬ t.2 ∣ t.1 ∧ t.1 * t.2 ∈ W) :
    tally L s ≤ firstMoment L W := by
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun t => mass L t.1 * (Λ t.2 / L)
  have eq : firstMoment L W = ∑ t ∈ W.sigma Nat.divisors, w t := by
    rw [sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [w, scale]
    rw [← ArithmeticFunction.vonMangoldt_sum]
    simp only [div_eq_mul_inv, mul_sum, sum_mul]
  rw [eq]
  refine sum_le_sum_of_injOn tag (tag_inj fun t ht => (hs t ht).1) ?_ ?_ ?_
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨hp, hpk, hw⟩ := hs t ht
    have hk : t.1 ≠ 0 := fun h => hpk (h.symm ▸ dvd_zero t.2)
    exact mem_sigma.mpr ⟨hw, Nat.mem_divisors.mpr
      ⟨dvd_mul_left _ _, mul_ne_zero hk hp.ne_zero⟩⟩
  · intro t ht
    obtain ⟨hp, hpk, _⟩ := hs t ht
    dsimp only [w, tag]
    rw [transport hp hpk, ArithmeticFunction.vonMangoldt_apply_prime hp, scale]
  · intro t _ _
    exact mul_nonneg (mass_nonneg hL.le _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le)

theorem actual_neighbours (K : ℕ) {L : ℝ} (hL : 0 < L) :
    tally L (oneStep K L) ≤ firstMoment L (shellSet K L) :=
  tally_le_firstMoment hL fun _ ht => (mem_filter.mp ht).2.2

def shellMoments (K : ℕ) (L iE : ℝ) : Moments where
  m := ∑ k ∈ shellSet K L, mass L k
  X := firstMoment L (shellSet K L)
  S := tally L (oneStep K L)
  iE := iE
  zW := ∑ t ∈ oneStep K L, mass L t.1 * scale L t.1 * primeWeight L t.2

/-- Of the four side conditions on the shell only its lower mass remains. -/
theorem actual_shell (K : ℕ) {L : ℝ} (hL : 0 < L) (iE ε : ℝ)
    (hm : 4 / 5 * δ - ε ≤ ∑ k ∈ shellSet K L, mass L k) :
    Shell (shellMoments K L iE) ε := by
  refine ⟨sum_nonneg (s := shellSet K L) (fun k _ => mass_nonneg hL.le k), hm, ?_, actual_neighbours K hL⟩
  dsimp only [shellMoments, firstMoment]
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hk).2.1.le (mass_nonneg hL.le k)

/-- The uncompressed WW entry in the upper triangle. -/
def rawWW (K : ℕ) (L : ℝ) : ℝ :=
  ∑ k ∈ shellSet K L, mass L k * (1 - β + scale L k) * (β - scale L k + 2 * δ)

theorem rawWW_bound (K : ℕ) {L : ℝ} (hL : 0 < L) :
    rawWW K L ≤ (β - 1 / 5 + 2 * δ) *
      ((1 - β) * (∑ k ∈ shellSet K L, mass L k) + firstMoment L (shellSet K L)) := by
  unfold rawWW firstMoment
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hlow := (mem_filter.mp hk).2.1
  have ht : 0 ≤ 1 - β + scale L k := by unfold β; linarith
  have he := mul_le_mul_of_nonneg_left
    (show β - scale L k + 2 * δ ≤ β - 1 / 5 + 2 * δ by linarith)
    (mul_nonneg (mass_nonneg hL.le k) ht)
  exact he.trans_eq (by ring)

end PrimeGaps
