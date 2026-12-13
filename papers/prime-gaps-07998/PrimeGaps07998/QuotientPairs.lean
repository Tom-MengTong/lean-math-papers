import PrimeGaps07998.SharpSplit
import PrimeGaps07998.SharpError

/-! Reindex the first actual prefix. The coefficient is not assumed
independent of its smoothness or of the active k interval. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset

def lam (L : ℝ) (K : Finset ℕ) : Column := coeff K L (fun _ => 1)

def weight (N Q : ℕ) (ν l : Column) (F : ℕ → ℕ → ℝ) :=
  ∑ B ∈ Icc 1 N, ∑ q ∈ Icc 1 Q, ν B * l q * F B q

def scalePair (F : ℝ → ℝ → ℝ → ℝ) (y z D : ℝ) (B q : ℕ) :=
  F (y / (B*q:ℝ)) (z / (B*q:ℝ)) (D/q)

theorem reindex (y z D : ℝ) (B q : ℕ) :
    (∑ r ∈ Icc 1 (⌊D⌋₊/q), interval y z (r*q*B)) = scalePair deficit y z D B q := by
  rw [scalePair,deficit,Nat.floor_div_natCast]
  refine sum_congr rfl fun r _ => ?_
  have e : ((r*q*B:ℕ):ℝ) = (B*q:ℝ) * r := by push_cast; ring
  rw [interval,primitive,primitive,e]
  unfold psiSum
  simp only [← div_div]
  ring

theorem row_eq {K : Finset ℕ} {Q : ℕ} (hc : Covers K (Icc 1 Q))
    (L y z D : ℝ) (B : ℕ) (ν : Column) :
    (∑ d ∈ Icc 1 ⌊D⌋₊, whole K L d * ν B * interval y z (d*B)) =
      ∑ q ∈ Icc 1 Q, ν B * lam L K q * scalePair deficit y z D B q := by
  simp only [whole,sieve_expansion hc, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,sum_multiples_div (mem_Icc.mp hq).1,← mul_sum,reindex]
  rw [mul_comm _ (ν B)]
  rfl

theorem reindex_form {K : Finset ℕ} {Q N : ℕ} (hc : Covers K (Icc 1 Q))
    {L t : ℝ} (hn : cutoff L t ≤ N) (ν : Column) (y z : ℝ) :
    form N (interval y z) (pref L t K) ν =
      weight N Q ν (lam L K) (scalePair deficit y z (Real.exp (t*L))) := by
  rw [form,sum_comm,weight]
  refine sum_congr rfl fun B hB => ?_
  rw [← row_eq hc]
  change (∑ d ∈ Icc 1 N, pref L t K d * ν B * interval y z (d*B)) =
    ∑ d ∈ Icc 1 (cutoff L t), whole K L d * ν B * interval y z (d*B)
  simp only [pref,ite_mul,zero_mul]
  rw [← sum_filter]
  have he : (Icc 1 N).filter (fun d => d ≤ cutoff L t) = Icc 1 (cutoff L t) := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  rw [he]

end PrimeGaps.Sharp
