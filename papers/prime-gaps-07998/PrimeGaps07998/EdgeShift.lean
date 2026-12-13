import PrimeGaps07998.InnerA
import PrimeGaps07998.Energy
import PrimeGaps07998.PrefixError

/-!
# A bounded column for the exact prime-power difference

Use the whole difference at once. A sample divisible by p has zero
response, without imposing a new coprimality restriction on the domain.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical
open scoped ArithmeticFunction

def jump (K p : ℕ) (f : Column) : Column :=
  fun k => if p ∣ k then f k else if k * p ≤ K then f (k*p) else 0

def step (q : ℕ) (a : Column) : Column := fun d => a d - a (d*q)

def link (N q : ℕ) (a b : Column) :=
  harm (N/q) (step q a) (step q b)

def linkWeight (L : ℝ) (q : ℕ) := Λ q / q / L

theorem rearrange (N : ℕ) (L : ℝ) (a b : Column) :
    edge N L a b = ∑ q ∈ ids N, linkWeight L q * link N q a b := by
  let F := fun n q : ℕ => Λ q / L * (a (n/q) - a n) * (b (n/q) - b n) / (n:ℝ)
  have hn : ∀ n ∈ ids N, n.divisors = (ids N).filter (· ∣ n) := by
    intro n hn
    ext q
    exact ⟨fun h => mem_filter.mpr ⟨covers_Icc N _ hn h,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,(Nat.ne_of_gt (mem_Icc.mp hn).1)⟩⟩
  calc
    _ = ∑ n ∈ ids N, ∑ q ∈ ids N, if q ∣ n then F n q else 0 := by
      refine sum_congr rfl fun n h => ?_
      rw [← sum_filter,← hn _ h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hp := (mem_Icc.mp hq).1
      rw [← sum_filter,ids,sum_multiples_div hp,link,harm,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [linkWeight,F,step,Nat.mul_div_cancel _ hp,Nat.cast_mul]
      rw [div_mul_eq_div_div]
      ring

theorem jump_step {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) (K : ℕ) (L : ℝ) (f : Column) :
    step (p^j) (R K L f) = R K L (jump K p f) := by
  funext d
  unfold step R ids
  rw [sieve_shift hp hj]
  simp only [sieve,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hd : p ∣ k
  · simp [jump,omitPrime,liftPrime,hd]
  · simp only [jump,omitPrime,liftPrime,ite_eq_right hd]; ring

theorem jump_zero {p K : ℕ} (h : K < p) (L : ℝ) (f : Column) :
    R K L (jump K p f) = 0 := by
  funext d
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  have hn : ¬p ∣ k := fun hd => h.not_ge ((Nat.le_of_dvd h1 hd).trans h2)
  have h3 : K < k*p := h.trans_le (Nat.le_mul_of_pos_left p h1)
  simp [jump,hn,h3.not_ge]

theorem small_jump {K p : ℕ} (h : 0 < p) {f : Column} (hf : Small K f) :
    Small K (jump K p f) := by
  intro k hk
  unfold jump
  split
  · exact hf _ hk
  split
  · rename_i hm
    exact hf _ (mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk).1 h,hm⟩)
  · norm_num

theorem power_link {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) (N K : ℕ) (L : ℝ) (f g : Column) :
    link N (p^j) (R K L f) (R K L g) =
      harm (N/p^j) (R K L (jump K p f)) (R K L (jump K p g)) := by
  rw [link,jump_step hp hj,jump_step hp hj]

theorem prime_link {p : ℕ} (hp : p.Prime) (N K : ℕ) (L : ℝ) (f g : Column) :
    link N p (R K L f) (R K L g) =
      harm (N/p) (R K L (jump K p f)) (R K L (jump K p g)) := by
  simpa using power_link hp (show 1 ≠ (0:ℕ) by decide) N K L f g

theorem prefix_abs {N K : ℕ} {L : ℝ} (hl : 100 ≤ L) (hN : N ≤ cutoff L 1) (hK : K ≤ cutoff L 1)
    {f g : Column} (hf : Small K f) (hg : Small K g) :
    ∑ d ∈ ids N, |R K L f d * R K L g d / d| ≤ 10 := by
  have hb (h : Column) (hh : Small K h) : harm N (R K L h) (R K L h) ≤ 10 :=
    SecondPrefix.norm (Or.inr ⟨ids K,h,Icc_subset_Icc_right hK,hh,rfl⟩) hl hN
  refine le_trans ?_ (show (harm N (R K L f) (R K L f) + harm N (R K L g) (R K L g)) / 2 ≤ 10
    by linarith only [hb f hf,hb g hg])
  rw [harm,harm,← sum_add_distrib,sum_div]
  refine sum_le_sum fun k _ => ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ k),
    ← add_div,div_right_comm _ (k:ℝ)]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [sq_nonneg (R K L f k + R K L g k)],
     by linarith only [sq_nonneg (R K L f k - R K L g k)]⟩) (Nat.cast_nonneg k)

theorem prefixes {N K : ℕ} {L : ℝ} (hl : 100 ≤ L)
    (hN : N ≤ cutoff L 1) (hK : K ≤ cutoff L 1) {f g : Column}
    (hf : Small K f) (hg : Small K g) :
    |harm N (R K L f) (R K L g)| ≤ 10 :=
  (abs_sum_le_sum_abs _ _).trans (prefix_abs hl hN hK hf hg)

end PrimeGaps.Pair
