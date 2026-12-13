import PrimeGaps07998.Rescaled
import PrimeGaps07998.Intervals

/-!
# Discrepancy on arbitrary supports and on a real square-root interval

The product of the level factors is the sieve level M^(11/9). All
four real endpoint conventions are inherited from Sharp.hits.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Upper
open Finset Fejer Real

def first (L : ℝ) := cutoff L (17/18)
def second (L : ℝ) := cutoff L (5/18)
def support (y z : ℝ) := Ioc ⌊y⌋₊ ⌊z⌋₊
def mass (S : Finset ℕ) (d : ℕ) := ((S.filter fun n => d ∣ n).card:ℝ)
def rem (S : Finset ℕ) (L : ℝ) (d : ℕ) := mass S d - exp L/d

def form (S : Finset ℕ) (L : ℝ) (W V : ℕ → ℂ) :=
  ∑ n ∈ Icc 1 (first L), ∑ r ∈ Icc 1 (second L),
    if n.Coprime r then W n * V r * (rem S L (n*r):ℂ) else 0

def Controls (S : Finset ℕ) (L E : ℝ) : Prop :=
  ∀ W V : ℕ → ℂ, (∀ n ∈ Icc 1 (first L), ‖W n‖ ≤ 1) →
    (∀ r ∈ Icc 1 (second L), ‖V r‖ ≤ 1) → ‖form S L W V‖ ≤ E

def expense (L : ℝ) := 25*boundConstant*L^5*exp (0.9982*L)

theorem multiples {y z : ℝ} {d : ℕ} (hy : y ≤ z) (hd : 0 < d) :
    mass (support y z) d = Sharp.hits (y/d) (z/d) := by
  have hh (N : ℕ) : (∑ n ∈ Icc 1 N, if d ∣ n then (1:ℝ) else 0) = ↑(N/d) := by
    rw [← sum_filter,sum_multiples_div hd]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  have ht := Sharp.sub_step _ _ (Nat.floor_mono hy) (fun n => if d ∣ n then (1:ℝ) else 0)
  rw [hh,hh,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at ht
  rw [mass,support,Sharp.hits,Nat.floor_div_natCast,Nat.floor_div_natCast,ht]

theorem form_interval {y z L : ℝ} (hy : y ≤ z) (hz : z-y = exp L) (W V : ℕ → ℂ) :
    form (support y z) L W V = coprimeRect y z W V (first L) (second L) := by
  refine sum_congr rfl (fun n hn => sum_congr rfl (fun r hr => ?_))
  have hp : 0 < n*r := Nat.mul_pos (mem_Icc.mp hn).1 (mem_Icc.mp hr).1
  have he : rem (support y z) L (n*r) = Sharp.saw (y/(n*r)) (z/(n*r)) := by
    rw [rem,multiples hy hp,Sharp.saw,← sub_div,hz,Nat.cast_mul]
  simp only [he,each]

theorem controls_interval {y z L : ℝ} (h : Ends L y z) (hl : 6 ≤ L)
    (hz : z-y = exp L) : Controls (support y z) L (expense L) := by
  intro W V hw hv
  rw [form_interval h.order hz]
  exact outer_coprime h hl (Nat.floor_le (exp_pos _).le) (Nat.floor_le (exp_pos _).le) hv hw

theorem controls_square {L : ℝ} (hl : 6 ≤ L) :
    Controls (support (exp L^2) (exp L^2+exp L)) L (expense L) := by
  have he : 1 ≤ exp L := one_le_exp_iff.mpr (by linarith)
  have hs : exp L ≤ exp L^2 := le_self_pow₀ he (by decide)
  refine controls_interval ⟨by linarith,by linarith,by linarith,
    by linarith,by linarith⟩ hl (by ring)

end PrimeGaps.Upper
