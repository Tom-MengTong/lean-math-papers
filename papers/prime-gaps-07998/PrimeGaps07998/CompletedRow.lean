import PrimeGaps07998.MissingCut
import PrimeGaps07998.FreeLog

/-! Reindex the exact completed and missing rows on their actual open-closed
intervals. The strict lower gates N < k and D*v < k remain separate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
open scoped ArithmeticFunction
variable {A D N T V p q : ℕ}

theorem open_multiples (hp : 0 < p) (l T : ℕ) (F : Column) :
    (∑ k ∈ Ioc l T with p ∣ k, F k) = ∑ m ∈ Ioc (l/p) (T/p), F (m*p) := by
  symm
  refine sum_bij' (fun m _ => m*p) (fun k _ => k/p) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mp h₁,
      (Nat.le_div_iff_mul_le hp).mp h₂⟩,dvd_mul_left _ _⟩
  · intro k hk
    obtain ⟨h,hk⟩ := mem_filter.mp hk
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_,Nat.div_le_div_right (mem_Ioc.mp h).2⟩
    rw [Nat.div_mul_cancel hk]
    exact (mem_Ioc.mp h).1
  · intro m _; exact Nat.mul_div_cancel _ hp
  · intro k hk; exact Nat.div_mul_cancel (mem_filter.mp hk).2
  · intro _ _;rfl

theorem kernel_inner (y z : ℝ) (m p q : ℕ) :
    kernel y z (m*p) q = inner y z (p*q) m := by
  unfold kernel inner
  push_cast
  rw [div_div,div_div,show (m:ℝ)*p*q = (p:ℝ)*q*m by ring]

def logSlice (N T : ℕ) (y z : ℝ) (q a : ℕ) :=
  ∑ m ∈ Ioc (N/a) (T/a), log m * inner y z (a*q) m

def cutSlice (N T D : ℕ) (y z : ℝ) (q a v : ℕ) :=
  ∑ m ∈ Ioc (max N (D*v)/(v*a)) (T/(v*a)), inner y z (↑(v*a)*q) m

theorem log_slice_eq (y z : ℝ) (l : Column) (N T A q : ℕ) :
    (∑ k ∈ Ioc N T, completions A l k * kernel y z k q) =
    ∑ a ∈ Icc 1 A, l a * logSlice N T y z q a := by
  simp only [completions,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hp : 0 < a := (mem_Icc.mp ha).1
  rw [← sum_filter,open_multiples hp,logSlice,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.mul_div_cancel _ hp,kernel_inner,mul_assoc]

theorem cut_slice_eq (y z : ℝ) (l : Column) (N T A D V q : ℕ) :
    (∑ k ∈ Ioc N T, missing A D V l k * kernel y z k q) =
    ∑ a ∈ Icc 1 A, ∑ v ∈ Icc 1 V, l a * Λ v * cutSlice N T D y z q a v := by
  simp only [missing,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have hp : 0 < v*a := Nat.mul_pos (mem_Icc.mp hv).1 (mem_Icc.mp ha).1
  have he : (Ioc N T).filter (fun k => v*a ∣ k ∧ D*v < k) =
      (Ioc (max N (D*v)) T).filter (fun k => v*a ∣ k) := by
    ext k
    simp only [mem_filter,mem_Ioc,max_lt_iff]
    tauto
  rw [← sum_filter,he,open_multiples hp,cutSlice,mul_sum]
  exact sum_congr rfl fun m _ => by rw [kernel_inner]

def row (N T : ℕ) (y z : ℝ) (ν : Column) (q : ℕ) :=
  ∑ k ∈ Ioc N T, packed N ν k * kernel y z k q

theorem row_exact {ν : Column} {L s : ℝ} {K : Finset ℕ}
    (hc : Covers K (Icc 1 A)) (hs : cutoff L s ≤ N)
    (hf : ∀ B ∈ Icc 1 N, ν B = pref L s K B) (T q : ℕ) (y z : ℝ) :
    row N T y z ν q =
      (∑ a ∈ Icc 1 A, lam L K a * logSlice N T y z q a) -
      ∑ a ∈ Icc 1 A, ∑ v ∈ Icc 1 (T/(cutoff L s+1)),
        lam L K a * Λ v * cutSlice N T (cutoff L s) y z q a v := by
  rw [row,← log_slice_eq,← cut_slice_eq,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hp : 0 < k := (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1
  rw [packed_exact hp (mem_Ioc.mp hk).2 hc hs hf,sub_mul]

end PrimeGaps.Sharp
