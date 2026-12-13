import PrimeGaps07998.CompletedRow

/-! A common envelope for the three genuine tags. It is essential to
charge the size of each divisor variable together with its own cutoff. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Real
variable {L t s y z : ℝ} {Q T a q p : ℕ} {K : Finset ℕ}

def tagCap (L t : ℝ) := cutoff L (t-0.79)
def top (L t y : ℝ) := ⌊y / exp (t*L)⌋₊
def cutV (L t s y : ℝ) := top L t y / (cutoff L s + 1)

theorem Tag.cap_support (h : Tag L t K) (hl : 0 ≤ L) :
    K ⊆ Icc 1 (Sharp.tagCap L t) := by
  cases h with
  | old hy ht hu =>
    apply Icc_subset_Icc_right (cutoff_mono hl _)
    unfold c at ht
    linarith
  | wideRow hy hu ht hl' =>
    apply Icc_subset_Icc_right (cutoff_mono hl _)
    unfold c at ht
    unfold wide
    linarith
  | shell =>
    refine (filter_subset _ _).trans (Icc_subset_Icc_right (cutoff_mono hl ?_))
    norm_num [H,β]

theorem Tag.covers (h : Tag L t K) (hl : 0 ≤ L) : Covers K (Icc 1 (tagCap L t)) :=
  fun _ hk => covers_Icc _ _ (h.cap_support hl hk)

theorem restrict_lam {A B : ℕ} (L : ℝ) (hA : Covers K (Icc 1 A))
    (hB : Covers K (Icc 1 B)) (f : Column) :
    (∑ q ∈ Icc 1 A, lam L K q * f q) = ∑ q ∈ Icc 1 B, lam L K q * f q := by
  have step (C : ℕ) (hC : Covers K (Icc 1 C)) :
      (∑ q ∈ Icc 1 C, lam L K q * f q) =
      ∑ k ∈ K, ∑ q ∈ k.divisors, mass L k * (fun _ : ℕ => (1:ℝ)) k *
        (ArithmeticFunction.moebius q:ℝ) * q * f q := by
    simp only [lam,coeff,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hC k hk)]
  exact (step A hA).trans (step B hB).symm

theorem tail_rows (h : Tag L t K) (hl : 0 ≤ L) (ν : Column) (y z : ℝ) :
    tailSum L t y z K ν = ∑ q ∈ Icc 1 (tagCap L t),
      lam L K q * row (cutoff L β) (top L t y) y z ν q := by
  have hc : Covers K (Icc 1 (cutoff L H)) := fun _ hk => covers_Icc _ _ (h.support hl hk)
  rw [← restrict_lam L hc (h.covers hl),tailSum,upperBody,sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [row,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem top_le (h : Regime L y z (exp (t*L))) :
    (top L t y:ℝ) ≤ 2*exp ((2-t)*L) := by
  refine (Nat.floor_le (div_nonneg h.y_pos.le (exp_pos _).le)).trans ?_
  rw [div_le_iff₀ (exp_pos _),mul_assoc,← exp_add,show (2-t)*L+t*L = L+L by ring,exp_add,← sq]
  exact h.ord.trans h.high

theorem cutV_le (h : Regime L y z (exp (t*L))) (s : ℝ) :
    (cutV L t s y:ℝ) ≤ 2*exp ((2-t-s)*L) := by
  have hn : (cutV L t s y:ℝ)*↑(cutoff L s+1) ≤ (top L t y:ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (top L t y) (cutoff L s+1))
  have he : exp (s*L) ≤ ((cutoff L s+1:ℕ):ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  apply le_of_mul_le_mul_right _ (exp_pos (s*L))
  rw [mul_assoc 2,← exp_add,show (2-t-s)*L+s*L = (2-t)*L by ring]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (hn.trans (top_le h))

theorem cap_le (L t : ℝ) : (tagCap L t:ℝ) ≤ exp ((t-0.79)*L) :=
  Nat.floor_le (exp_pos _).le

theorem cap_index (hq : q ∈ Icc 1 (tagCap L t)) : (q:ℝ) ≤ exp ((t-0.79)*L) :=
  (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (cap_le L t)

theorem free_gates (h : Regime L y z (exp (t*L))) (hq : q ∈ Icc 1 (tagCap L t))
    (hp : 0 < p) :
    1 ≤ (p:ℝ)*q ∧ (↑(top L t y / p):ℝ) * (p*q) ≤ 2*exp (1.21*L) := by
  have hq' : 1 ≤ q := (mem_Icc.mp hq).1
  refine ⟨by exact_mod_cast (one_le_mul_of_one_le_of_one_le hp hq'),?_⟩
  have hn : (↑(top L t y/p):ℝ)*p ≤ (top L t y:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (top L t y) p
  rw [← mul_assoc]
  refine (mul_le_mul (hn.trans (top_le h)) (cap_index hq)
    (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_assoc,← exp_add];ring_nf

end PrimeGaps.Sharp
