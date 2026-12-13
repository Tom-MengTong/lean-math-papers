import PrimeGaps07998.ShortPeel

/-!
# The actual product column Bv

The upper bound B ≤ N stays inside the coefficient. The sharp product
cutoff is floor(y / D) even if y / D is an integer.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
open scoped ArithmeticFunction

def packed (N : ℕ) (ν : Column) (k : ℕ) :=
  ∑ B ∈ Icc 1 N, if B ∣ k then ν B * Λ (k/B) else 0

theorem packed_eq (N : ℕ) (ν : Column) (k : ℕ) :
    packed N ν k =
    ∑ B ∈ (Icc 1 N).filter (· ∣ k), ν B * Λ (k/B) := by
  rw [packed,sum_filter]

theorem packed_bound {L : ℝ} {ν : Column} (hl : 100 ≤ L)
    (h : Atom L ν ∨ ν = unitCol) {k : ℕ} (hk : 0 < k) :
    |packed (cutoff L β) ν k| ≤ columnLimit L * log k := by
  rw [packed_eq _ _ _,← ArithmeticFunction.vonMangoldt_sum,← Nat.sum_div_divisors,mul_sum]
  have hs : (Icc 1 (cutoff L β)).filter (· ∣ k) ⊆ k.divisors :=
    fun B hB => Nat.mem_divisors.mpr ⟨(mem_filter.mp hB).2,hk.ne'⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (column_pos L).le ArithmeticFunction.vonMangoldt_nonneg))
  refine sum_le_sum (fun B hb => ?_)
  rw [abs_mul,abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n:=k/B))]
  exact mul_le_mul_of_nonneg_right (atom_small hl h (mem_filter.mp hb).1)
    ArithmeticFunction.vonMangoldt_nonneg

theorem pack (N T : ℕ) (ν F : Column) :
    (∑ B ∈ Icc 1 N, ∑ v ∈ Icc 1 (T/B), ν B * Λ v * F (v*B)) =
    ∑ k ∈ Icc 1 T, packed N ν k * F k := by
  simp only [packed,sum_mul]
  rw [sum_comm (s:=Icc 1 T)]
  refine sum_congr rfl (fun B hb => ?_)
  have hp : 0 < B := (mem_Icc.mp hb).1
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,sum_multiples_div hp]
  simp only [Nat.mul_div_cancel _ hp]

def initial (N Q : ℕ) (y z : ℝ) (ν l : Column) :=
  weight N Q ν l (fun B q => log (y/(B*q)) * kernel y z B q)

def body (N Q T : ℕ) (y z : ℝ) (ν l : Column) :=
  weight T Q (packed N ν) l (kernel y z)

def upperBody (N Q T : ℕ) (y z : ℝ) (ν l : Column) :=
  ∑ k ∈ Ioc N T, ∑ q ∈ Icc 1 Q, packed N ν k * l q * kernel y z k q

theorem pack_one {N : ℕ} {q : ℕ} {D : ℝ} (hd : 0 < D) (hq : 0 < q)
    (y z : ℝ) (ν l : Column) :
    (∑ B ∈ Icc 1 N, ν B * l q * scalePair discrepancy y z D B q) =
    (∑ k ∈ Icc 1 ⌊y/D⌋₊, packed N ν k * l q * kernel y z k q) -
    ∑ B ∈ Icc 1 N, ν B * l q * (log (y/(B*q)) * kernel y z B q) := by
  have h := pack N ⌊y/D⌋₊ ν (fun k => l q * kernel y z k q)
  simp only [← mul_assoc] at h
  rw [← h,← sum_sub_distrib]
  refine sum_congr rfl (fun B hb => ?_)
  unfold scalePair discrepancy
  rw [scale_cancel y D (mem_Icc.mp hb).1 hq hd,Nat.floor_div_natCast,mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl (fun v _ => ?_)
  have he (X : ℝ) : X/(B*q:ℝ)/v = X/((↑(v*B):ℝ)*q) := by push_cast;ring
  rw [he,he,kernel]
  ring

theorem pack_error {L D y z : ℝ} (h : Regime L y z D)
    (ν l : Column) :
    weight (cutoff L β) (cutoff L H) ν l (scalePair discrepancy y z D) =
    body (cutoff L β) (cutoff L H) ⌊y/D⌋₊ y z ν l - initial (cutoff L β) (cutoff L H) y z ν l := by
  rw [body,initial,weight,weight,weight]
  conv_lhs => rw [sum_comm]
  conv_rhs =>
    lhs
    rw [sum_comm]
  conv_rhs =>
    rhs
    rw [sum_comm]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun q hq => pack_one h.d_pos (mem_Icc.mp hq).1 y z ν l

theorem split_body {N Q T : ℕ} (hnt : N ≤ T) (y z : ℝ) (ν l : Column) :
    body N Q T y z ν l =
      weight N Q (packed N ν) l (kernel y z) + upperBody N Q T y z ν l := by
  rw [add_comm,← sub_eq_iff_eq_add]
  exact sub_step _ _ hnt _

end PrimeGaps.Sharp
