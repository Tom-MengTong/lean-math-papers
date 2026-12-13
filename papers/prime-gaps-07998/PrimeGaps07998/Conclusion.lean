import PrimeGaps07998.FiveColumns
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The passage from the analytic obstruction to the prime-gap theorem

The proof first obtains an eventual upper bound at every larger constant.
It proves that the real-valued limsup is a genuine finite limsup before
using it. In particular, there is no default-value loophole if the
normalized gaps were unbounded.
-/
noncomputable section
open Filter
namespace PrimeGaps

def ratioCap : ℝ := 834050619151 / 1000000000000
def gapBound : ℝ := 7997711387038939 / 10000000000000000
def headline : ℝ := 7998 / 10000

theorem gap_arithmetic : costCap * ratioCap = gapBound ∧ gapBound < headline := by
  norm_num [costCap, ratioCap, gapBound, headline]

/-- Natural logarithms. The index n = 0 gives the prime 2. -/
def primeAt (n : ℕ) : ℝ := Nat.nth Nat.Prime n
def gapScale (x : ℝ) : ℝ := Real.sqrt x * Real.log x
def normalizedGap (n : ℕ) : ℝ :=
  (primeAt (n + 1) - primeAt n) / gapScale (primeAt n)

def hit (x t : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + t * gapScale x

def GapTheorem : Prop :=
  IsBoundedUnder (· ≤ ·) atTop normalizedGap ∧
  limsup normalizedGap atTop ≤ gapBound ∧
  gapBound < headline ∧
  ∀ᶠ x : ℝ in atTop, hit x headline

theorem primeAt_gt_one (n : ℕ) : 1 < primeAt n := by
  unfold primeAt
  exact_mod_cast (Nat.prime_nth_prime n).one_lt

theorem primeAt_strict : StrictMono primeAt := by
  intro i j hij
  unfold primeAt
  exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime hij

theorem primeAt_tendsto : Tendsto primeAt atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  have h := Nat.add_two_le_nth_prime n
  have h' : n ≤ Nat.nth Nat.Prime n := (Nat.le_add_right n 2).trans h
  unfold primeAt
  exact_mod_cast h'

theorem scale_prime_pos (n : ℕ) : 0 < gapScale (primeAt n) :=
  mul_pos (Real.sqrt_pos.mpr (lt_trans zero_lt_one (primeAt_gt_one n)))
    (Real.log_pos (primeAt_gt_one n))

theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ normalizedGap n :=
  div_nonneg (sub_nonneg.mpr (primeAt_strict (Nat.lt_succ_self n)).le)
    (scale_prime_pos n).le

/-- No primality assumption on a real left endpoint is implicit in hit.
When it is a prime, the next prime is the first admissible point. -/
theorem gap_le_of_hit {n : ℕ} {t : ℝ} (h : hit (primeAt n) t) :
    normalizedGap n ≤ t := by
  obtain ⟨q, hq, hleft, hright⟩ := h
  have hnext : primeAt (n + 1) ≤ (q : ℝ) := by
    have hnat : Nat.nth Nat.Prime (n + 1) ≤ q := by
      by_contra! hsmall
      have : q ≤ Nat.nth Nat.Prime n := Nat.le_nth_of_lt_nth_succ hsmall hq
      exact (not_le.mpr hleft) (by unfold primeAt; exact_mod_cast this)
    unfold primeAt
    exact_mod_cast hnat
  apply (div_le_iff₀ (scale_prime_pos n)).mpr
  linarith only [hnext, hright]

theorem conclusion_of_eventual
    (h : ∀ t : ℝ, gapBound < t → ∀ᶠ x : ℝ in atTop, hit x t) : GapTheorem := by
  have hgap : ∀ t : ℝ, gapBound < t → ∀ᶠ n in atTop, normalizedGap n ≤ t := by
    intro t ht
    exact (primeAt_tendsto.eventually (h t ht)).mono fun _ hn => gap_le_of_hit hn
  have hub := isBoundedUnder_of_eventually_le (hgap headline gap_arithmetic.2)
  have hlb := isCoboundedUnder_le_of_eventually_le (f := normalizedGap) atTop
    (Eventually.of_forall normalizedGap_nonneg)
  exact ⟨hub, (limsup_le_iff' hlb hub).mpr hgap, gap_arithmetic.2, h _ gap_arithmetic.2⟩

structure TestData where
  value : ℝ
  wing : ℝ
  norm : ℝ

def TestData.denom (F : TestData) : ℝ := F.value - 36 / 11 * F.wing

/-- Rounded upper inputs, on the safe side. The numerical work in WITNESS.txt
is not automatically a proof of these hypotheses. -/
structure WitnessBounds (F : TestData) : Prop where
  zero : F.value = 13000000000001 / 13000000000000
  wing_nonneg : 0 ≤ F.wing
  wing_hi : F.wing ≤ 3093965655907692902 / 10 ^ 20
  norm_nonneg : 0 ≤ F.norm
  norm_hi : F.norm ≤ (74959688984412402208 + 21753036725997) / 10 ^ 20

theorem WitnessBounds.den_pos {F : TestData} (h : WitnessBounds F) :
    89874294217037060 / 10 ^ 17 < F.denom := by
  unfold TestData.denom
  linarith only [h.zero, h.wing_hi]

theorem WitnessBounds.positive {F : TestData} (h : WitnessBounds F) : 0 < F.denom :=
  lt_trans (by norm_num) h.den_pos

theorem WitnessBounds.ratio {F : TestData} (h : WitnessBounds F) :
    F.norm / F.denom < ratioCap := by
  apply (div_lt_iff₀ h.positive).mpr
  unfold ratioCap
  linarith only [h.den_pos, h.norm_hi]

/-- The analytic conclusion of SPECTRUM §4 for a single fixed test. -/
def Obstruction (F : TestData) : Prop :=
  ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ < a₂ → (∃ᶠ x : ℝ in atTop, ¬ hit x a₂) →
    a₁ * F.denom ≤ costCap * F.norm

theorem eventual_of_obstruction {F : TestData} (h : WitnessBounds F) (ho : Obstruction F)
    (t : ℝ) (ht : gapBound < t) : ∀ᶠ x : ℝ in atTop, hit x t := by
  by_contra hex
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have ha0 : 0 < a := lt_trans (by norm_num [gapBound]) ha
  have he := ho a t ha0 hat (not_eventually.mp hex)
  have ha' : a ≤ costCap * (F.norm / F.denom) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ h.positive).mpr he
  have hlt := mul_lt_mul_of_pos_left h.ratio (show 0 < costCap by norm_num [costCap])
  rw [gap_arithmetic.1] at hlt
  exact (not_le.mpr ha) (ha'.trans hlt.le)

theorem conclusion_of_obstruction {F : TestData} (h : WitnessBounds F) (ho : Obstruction F) :
    GapTheorem :=
  conclusion_of_eventual (eventual_of_obstruction h ho)

end PrimeGaps
