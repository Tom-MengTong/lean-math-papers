import PrimeGaps07998.Radical

/-!
# Exact local orthogonality

The product measure here is a majorant for the truncated harmonic sum
of a square, not an equality for the harmonic measure itself. Only the
auxiliary product space is diagonal.
-/
noncomputable section
namespace PrimeGaps.Radical
open Finset LocalMass
open scoped ArithmeticFunction ArithmeticFunction.Moebius

def row (T : Finset ℕ) (p : ℕ) : ℝ := if p ∈ T then 1 - (p : ℝ) else 1
def basis (S T : Finset ℕ) : ℝ := ∏ p ∈ S, row T p
def inner (P T U : Finset ℕ) : ℝ := ∑ S ∈ P.powerset, wt S * basis S T * basis S U

variable {P T U : Finset ℕ}

theorem basis_local {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    basis n.primeFactors k.primeFactors = localFactor n k := by
  have hi : (∏ p ∈ k.primeFactors, (1 - cut n p)) =
      ∏ p ∈ k.primeFactors, if p ∈ n.primeFactors then 1 - (p : ℝ) else 1 := by
    refine prod_congr rfl fun p hp => ?_
    simp only [cut_eval,Nat.mem_primeFactors,hn,Nat.prime_of_mem_primeFactors hp,
      ne_eq,not_false_eq_true,true_and,and_true]
    split <;> simp
  unfold localFactor basis row
  rw [hi,← prod_filter,← prod_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]

theorem inner_prod (P T U : Finset ℕ) :
    inner P T U =
      ∏ p ∈ P, (1 + ((p : ℝ)-1)⁻¹ * row T p * row U p) := by
  rw [prod_one_add]
  simp only [inner,wt,basis,prod_mul_distrib]

theorem inner_comm (P T U : Finset ℕ) : inner P T U = inner P U T := by
  exact sum_congr rfl fun _ _ => by ring

theorem one_missing (hP : AllPrime P) {p : ℕ} (hp : p ∈ P) (ht : p ∈ T) (hu : p ∉ U) :
    inner P T U = 0 := by
  rw [inner_prod]
  refine prod_eq_zero hp ?_
  have h : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
  rw [row,row,ite_eq_left ht,ite_eq_right hu]
  linarith only [inv_mul_cancel₀ (sub_pos.mpr h).ne']

theorem orthogonal (hP : AllPrime P) (ht : T ⊆ P) (hu : U ⊆ P) (hne : T ≠ U) :
    inner P T U = 0 := by
  by_contra h
  apply hne
  ext p
  exact ⟨fun hm => by_contra fun hn => h (one_missing hP (ht hm) hm hn),
    fun hm => by_contra fun hn => h ((inner_comm P T U).trans (one_missing hP (hu hm) hm hn))⟩

theorem diagonal (hP : AllPrime P) (ht : T ⊆ P) : wt T * inner P T T = Z P := by
  have he : wt T = ∏ p ∈ P, if p ∈ T then ((p : ℝ)-1)⁻¹ else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,wt]
  rw [he,inner_prod,← prod_mul_distrib,Z_prod]
  refine prod_congr rfl fun p hp => ?_
  have h : 1 < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
  by_cases hm : p ∈ T
  · rw [row,ite_eq_left hm,ite_eq_left hm]
    have h0 : ((p : ℝ)-1)⁻¹ * (1-p) = -1 := by
      linarith only [inv_mul_cancel₀ (sub_pos.mpr h).ne']
    rw [h0]
    linarith only [inv_mul_cancel₀ (sub_pos.mpr h).ne']
  · simp [row,hm]

theorem mass_eq (L : ℝ) {k : ℕ} (hk : Squarefree k) :
    mass L k = wt k.primeFactors / L := by
  have h : AllPrime k.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have he : value k.primeFactors = k := Nat.prod_primeFactors_of_squarefree hk
  rw [← wt_eq h,he,mass,unscaled,mul_comm L,div_mul_eq_div_div]

theorem absent (L : ℝ) {k : ℕ} (hk : ¬Squarefree k) : mass L k = 0 := by
  simp [mass,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]

theorem matrix (hP : AllPrime P) {k l : ℕ} (hk : k.primeFactors ⊆ P)
    (hl : l.primeFactors ⊆ P) (L : ℝ) :
    mass L k * mass L l * inner P k.primeFactors l.primeFactors =
      if k = l then Z P / L * mass L k else 0 := by
  by_cases h : k = l
  · subst l
    rw [ite_eq_left rfl]
    by_cases hs : Squarefree k
    · rw [mass_eq L hs,← diagonal hP hk]
      ring
    · simp [absent L hs]
  rw [ite_eq_right h]
  by_cases hs : Squarefree k
  · by_cases hs' : Squarefree l
    · have hn : k.primeFactors ≠ l.primeFactors := by
        intro he
        apply h
        calc
          _ = value k.primeFactors := (Nat.prod_primeFactors_of_squarefree hs).symm
          _ = value l.primeFactors := by rw [he]
          _ = l := Nat.prod_primeFactors_of_squarefree hs'
      rw [orthogonal hP hk hl hn,mul_zero]
    · simp [absent L hs']
  · simp [absent L hs]

end PrimeGaps.Radical
