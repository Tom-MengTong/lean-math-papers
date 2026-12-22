import RMMean
/-! On a retained row the mixed rank controls both terms of the error.
No threshold on either of the two prime counts is needed. -/
open Finset FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag
variable {n h Y : ℕ} {m : List ℕ} {ν : Bool} {l k : ℤ} {P Q : Finset ℕ} {V : Places}

lemma per_frame {k : ℕ} (d : Frame k) (c : ℕ) :
    d.expense ≤ 12*(2:ℝ)⁻¹^c + 2*2^(2*c)*(2:ℝ)⁻¹^d.rank := by
  by_cases hc : 2*c ≤ d.rank
  · exact (d.cheap (hc.trans (Columns.rank_le d)) (by omega)).trans
      (le_add_of_nonneg_right (by positivity))
  · have h : (2:ℝ)^d.rank ≤ 2^(2*c) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine (min_le_left 2 _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [inv_pow, ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    gcongr

def rate (h n c : ℕ) := 12*(2:ℝ)⁻¹^c + 2*2^(2*c)*kernelScale h n

theorem retained (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples (n+1) Q) (big : ∀ q ∈ Q, 34 ≤ q)
    (hP : P ⊆ range Y) (pos : ∀ p ∈ P, 0 < width l k p)
    (f : Marks V ν l k (n+1) h P Q)
    (rule : ∀ p e, MixedRule ν l k p m (f m p e).frame) (c : ℕ) :
    (∑ p ∈ good P l k h m, (matrix f m p).expense) ≤
      rate h (n+1) c * (Y + (twist m:ℝ)) := by
  classical
  have he := mean z old hm big hP pos f rule
  have ht : ((good P l k h m).card:ℝ) ≤ Y + (twist m:ℝ) := by
    apply le_add_of_le_of_nonneg _ (Nat.cast_nonneg _)
    have hs : good P l k h m ⊆ P := filter_subset _ _
    exact_mod_cast (card_le_card (hs.trans hP)).trans (card_range Y).le
  refine le_trans (sum_le_sum (fun p _ => per_frame (matrix f m p) c)) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,rate,add_mul,
    mul_comm ((good P l k h m).card:ℝ),mul_assoc (2*2^(2*c):ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity))

#print axioms per_frame
#print axioms retained
end FourSelmer.Diag
