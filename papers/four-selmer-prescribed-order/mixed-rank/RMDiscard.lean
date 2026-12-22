import RMSample
/-! Return to the uniform measure on twist products, accounting once
for each of the three exclusion tests together. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.Pick
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag
open scoped Classical
variable {n h Z : ℕ} {P Q : Finset ℕ} {l k : ℤ} {A B : ℝ}

lemma discarded_eq (m : List ℕ) :
    P \ good P l k h m = rejected P (affineValue l k) h m := by
  ext p
  simp only [mem_sdiff,good,rejected,mem_filter]
  tauto

theorem two_costs (D : Data n) (hn : n = 2*h) (hq : Pool Z Q)
    (hp : 0 < P.card) (hd : 0 < (twists (2*h) Q).card)
    (hr : ((rejectedPairs P (affineValue l k) h Q).card:ℝ) /
            ((P.card:ℝ) * (twists (2*h) Q).card) ≤ B)
    (he : ∀ m ∈ tuples n Q, (∑ p ∈ good P l k h m, (D m p).expense) ≤ A*P.card) :
    charge P Q (good P l k h) D ≤ 2*B + A := by
  subst n
  have hc : 0 < count (2*h) Q := by
    rw [twist_card hq]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr hd)
  have ht : 0 < ((P.card:ℝ) * (twists (2*h) Q).card) := by positivity
  have hx : discarded P (affineValue l k) h Q ≤ B * (count (2*h) Q * P.card) := by
    rw [discarded_pairs hq,twist_card hq]
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hr)
      (Nat.cast_nonneg (α:=ℝ) (2*h).factorial)).trans_eq ?_
    ring
  have hy : (∑ m ∈ tuples (2*h) Q, ∑ p ∈ good P l k h m, (D m p).expense) ≤
      A*(count (2*h) Q*P.card) := by
    refine (sum_le_sum he).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,count]
    ring
  rw [charge,div_le_iff₀ (by positivity)]
  simp only [cost,discarded_eq,sum_add_distrib,←mul_sum]
  unfold discarded at hx
  linarith only [hx,hy]

#print axioms two_costs
end FourSelmer.Diag
