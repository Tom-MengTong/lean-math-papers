import PrimeGaps07998.HarmonicNorm

/-!
# A joint divisor law and its once-deleted version

All coefficients here retain the actual squarefree support. Selecting a
fixed set of primes T costs exactly the reciprocal of their product.
The use of an erased prime is for extracting the log-lcm term.
-/
noncomputable section
namespace PrimeGaps.Radical
open Finset LocalMass
variable {P T S : Finset ℕ} {q r : ℕ}

theorem required (hP : AllPrime P) (ht : T ⊆ P) :
    ∑ S ∈ P.powerset, (if T ⊆ S then wt S else 0) = Z P / value T := by
  let u := fun p : ℕ => ((p:ℝ)-1)⁻¹
  let v := fun p => if p ∈ T then (0:ℝ) else 1
  have h1 : ∀ S : Finset ℕ, (∏ p ∈ P \ S, v p) = if T ⊆ S then 1 else 0 := by
    intro S
    by_cases hs : T ⊆ S
    · rw [ite_eq_left hs]
      refine prod_eq_one fun p hp => ?_
      exact ite_eq_right (fun hm => (mem_sdiff.mp hp).2 (hs hm))
    · rw [ite_eq_right hs]
      obtain ⟨p,hp,hn⟩ := not_subset.mp hs
      exact prod_eq_zero (mem_sdiff.mpr ⟨ht hp,hn⟩) (ite_eq_left hp)
  have h2 : (value T : ℝ) = ∏ p ∈ P, if p ∈ T then (p:ℝ) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,value,Nat.cast_prod]
  have h3 : ∑ S ∈ P.powerset, (if T ⊆ S then wt S else 0) = ∏ p ∈ P, (u p + v p) := by
    rw [prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [h1]
    split <;> simp [wt,u]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (value_pos (hP.sub ht)).ne')).mpr
  rw [h2,h3,← prod_mul_distrib,Z_prod]
  refine prod_congr rfl fun p hp => ?_
  have h : 1 < (p:ℝ) := by exact_mod_cast (hP p hp).one_lt
  by_cases hm : p ∈ T
  · simp only [u,v,ite_eq_left hm,add_zero]
    linarith only [inv_mul_cancel₀ (sub_pos.mpr h).ne']
  · simp [u,v,hm,add_comm]

theorem divides (hS : AllPrime S) (hq : Squarefree q) :
    q ∣ value S ↔ q.primeFactors ⊆ S := by
  have he := Nat.prod_primeFactors_dvd_iff (n := q) (value_pos hS).ne'
  rwa [Nat.prod_primeFactors_of_squarefree hq,value_factors hS] at he

def joint (q r : ℕ) := q.primeFactors ∪ r.primeFactors

theorem joint_primes (q r : ℕ) : AllPrime (joint q r) := by
  intro p hp
  rcases mem_union.mp hp with h|h <;> exact Nat.prime_of_mem_primeFactors h

theorem joint_value (hq : Squarefree q) (hr : Squarefree r) :
    value (joint q r) = Nat.lcm q r := by
  have hn := Nat.lcm_pos (Nat.pos_of_ne_zero hq.ne_zero) (Nat.pos_of_ne_zero hr.ne_zero)
  apply Nat.dvd_antisymm
  · refine dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) ?_)
      (Nat.prod_primeFactors_dvd (q.lcm r))
    exact union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hn.ne')
      (Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hn.ne')
  · exact Nat.lcm_dvd ((divides (joint_primes _ _) hq).mpr subset_union_left)
      ((divides (joint_primes _ _) hr).mpr subset_union_right)

theorem joint_log (hq : Squarefree q) (hr : Squarefree r) :
    Real.log ↑(q.lcm r) = ∑ p ∈ joint q r, Real.log p := by
  rw [← joint_value hq hr,value,Nat.cast_prod]
  exact Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (joint_primes _ _ _ hp).ne_zero

theorem deletion (hP : AllPrime P) (ht : joint q r ⊆ P)
    (hq : Squarefree q) (hr : Squarefree r) (p : ℕ) :
    (∑ S ∈ P.powerset,
      if q ∣ value (S.erase p) ∧ r ∣ value (S.erase p) then wt S else 0) =
      if p ∈ joint q r then 0 else Z P / (q.lcm r) := by
  have he : ∀ S ∈ P.powerset,
      (q ∣ value (S.erase p) ∧ r ∣ value (S.erase p)) ↔ joint q r ⊆ S ∧ p ∉ joint q r := by
    intro S hs
    have ha := hP.sub ((erase_subset p S).trans (mem_powerset.mp hs))
    rw [divides ha hq,divides ha hr,← union_subset_iff,subset_erase]
    rfl
  by_cases hh : p ∈ joint q r
  · rw [ite_eq_left hh]
    exact sum_eq_zero fun S hs => by simp [he S hs,hh]
  · rw [ite_eq_right hh,← joint_value hq hr,← required hP ht]
    exact sum_congr rfl fun S hs => by simp [he S hs,hh]

end PrimeGaps.Radical
