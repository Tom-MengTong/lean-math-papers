import PrimeGaps07998.HarmonicError
import PrimeGaps07998.MassBound
import Mathlib.Data.Nat.Squarefree

/-!
# The harmonic measure on sets of prime factors

A finite comparison with the product measure. No passage to an Euler
product at its pole is needed. The induction removes one copy of every
prime in the support simultaneously.
-/
noncomputable section
namespace PrimeGaps.Radical
open Finset LocalMass

def value (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def wt (S : Finset ℕ) : ℝ := ∏ p ∈ S, ((p : ℝ) - 1)⁻¹
def Z (P : Finset ℕ) : ℝ := ∑ S ∈ P.powerset, wt S

variable {P S : Finset ℕ} {N : ℕ}

theorem value_pos (hS : AllPrime S) : 0 < value S :=
  prod_pos fun p hp => (hS p hp).pos

theorem value_factors (hS : AllPrime S) : (value S).primeFactors = S :=
  Nat.primeFactors_prod hS

theorem wt_pos (hS : AllPrime S) : 0 < wt S :=
  prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr (by exact_mod_cast (hS p hp).one_lt))

theorem Z_pos (hP : AllPrime P) : 0 < Z P :=
  sum_pos (fun _ hs => wt_pos (hP.sub (mem_powerset.mp hs))) (powerset_nonempty P)

theorem wt_eq (hS : AllPrime S) : unscaled (value S) = wt S := by
  have h : ∀ n, unscaled n = mass 1 n := by simp [unscaled,mass]
  induction S using Finset.induction_on with
  | empty => simp [value,wt,h]
  | @insert p S hn ih =>
    have hP := hS p (mem_insert_self _ _)
    have hQ := hS.sub (subset_insert _ _)
    have hd : ¬p ∣ value S := by
      intro hh
      have hm := Nat.mem_primeFactors.mpr ⟨hP,hh,(value_pos hQ).ne'⟩
      exact hn (value_factors hQ ▸ hm)
    have he : value (insert p S) = value S * p := by rw [value,prod_insert hn,mul_comm,value]
    rw [he,h,mass_mul_prime hP hd,← h,ih hQ,wt,wt,prod_insert hn,div_eq_mul_inv,mul_comm]

theorem Z_prod (P : Finset ℕ) : Z P = ∏ p ∈ P, (1 + ((p : ℝ)-1)⁻¹) := by
  rw [prod_one_add]
  rfl

theorem Z_value (hS : AllPrime S) : Z S = value S * wt S := by
  rw [Z_prod,value,wt,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h : 1 < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
  exact (show 1 + ((p:ℝ)-1)⁻¹ = p * ((p:ℝ)-1)⁻¹ by
    linarith only [mul_inv_cancel₀ (sub_pos.mpr h).ne'])

def fiber (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N with n.primeFactors = S, (n : ℝ)⁻¹

theorem fiber_empty (N : ℕ) : fiber N ∅ ≤ wt ∅ := by
  have hi : (Icc 1 N).filter (fun n : ℕ => n.primeFactors = ∅) ⊆ {1} := by
    intro n hn
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    simp only [Nat.primeFactors_eq_empty] at he
    exact mem_singleton.mpr (he.resolve_left (Nat.ne_of_gt (mem_Icc.mp hm).1))
  refine (sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => by positivity) :
    fiber N ∅ ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ)⁻¹).trans ?_
  simp [wt]

theorem fibers_total (S : Finset ℕ) (N : ℕ) :
    ∑ U ∈ S.powerset, fiber N U =
      ∑ m ∈ Icc 1 N, if m.primeFactors ⊆ S then (m : ℝ)⁻¹ else 0 := by
  simp only [fiber,sum_filter]
  rw [sum_comm]
  simp [mem_powerset]

theorem peel (hS : AllPrime S) (N : ℕ) :
    (value S : ℝ) * fiber N S ≤ ∑ U ∈ S.powerset, fiber (N / value S) U := by
  have h : 0 < value S := value_pos hS
  have he : fiber N S = ∑ n ∈ Icc 1 N with value S ∣ n,
      if n.primeFactors = S then (n : ℝ)⁻¹ else 0 := by
    rw [fiber,sum_filter,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hm : n.primeFactors = S
    · have hd : value S ∣ n := by rw [← hm]; exact Nat.prod_primeFactors_dvd n
      simp [hm,hd]
    · simp [hm]
  rw [he,sum_multiples_div h,mul_sum,fibers_total]
  refine sum_le_sum fun m hm => ?_
  by_cases heq : (m * value S).primeFactors = S
  · have hs : m.primeFactors ⊆ S := by
      rw [← heq]
      exact Nat.primeFactors_mono (dvd_mul_right _ _)
        (Nat.mul_pos (mem_Icc.mp hm).1 h).ne'
    rw [ite_eq_left heq,ite_eq_left hs,Nat.cast_mul,mul_inv_rev,← mul_assoc,
      mul_inv_cancel₀ (by positivity),one_mul]
  · rw [ite_eq_right heq,mul_zero]
    split <;> positivity

theorem fiber_bound (N : ℕ) (S : Finset ℕ) (hS : AllPrime S) : fiber N S ≤ wt S := by
  induction N using Nat.strong_induction_on generalizing S with
  | h N ih =>
    by_cases h0 : N = 0
    · simpa [h0,fiber] using (wt_pos hS).le
    rcases S.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact fiber_empty _
    have h : 1 < value S := (hS p hp).one_lt.trans_le
      (Nat.le_of_dvd (value_pos hS) (dvd_prod_of_mem _ hp))
    have hi := Nat.div_lt_self (Nat.pos_of_ne_zero h0) h
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < value S by exact_mod_cast value_pos hS)
    rw [← Z_value hS]
    exact (peel hS N).trans (sum_le_sum fun _ hs => ih _ hi _ (hS.sub (mem_powerset.mp hs)))

theorem dominate (hP : AllPrime P) (hc : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ P)
    (g : Finset ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (g n.primeFactors)^2 / n ≤
      ∑ S ∈ P.powerset, wt S * (g S)^2 := by
  rw [← sum_fiberwise_of_maps_to (g := Nat.primeFactors) (t := P.powerset)
    (fun n hn => mem_powerset.mpr (hc n hn))]
  refine sum_le_sum fun S hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (fiber_bound N S (hP.sub (mem_powerset.mp hs))) (sq_nonneg (g S)))
  rw [fiber,sum_mul]
  exact le_of_eq (sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]; ring)

end PrimeGaps.Radical
