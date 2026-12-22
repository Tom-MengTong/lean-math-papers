import RZBudget
import RZJacobi

/-! The two side sizes and the actual mixed rank for one fixed tuple.
The excluded set comes from the ambient interval, not from the
population of primes. -/
open Finset Real FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag.Window

variable {n h Y : ℕ} {m : List ℕ} {ν : Bool} {l k : ℤ} {P Q : Finset ℕ}

def Band (m : List ℕ) (h : ℕ) (p : ℤ) : Prop :=
  |((hits m p).card:ℝ)-h| < √(h:ℝ)*√(√(h:ℝ))

/-- Uniform for each choice of the affine tuple and each initial
selection of primes. Only the rank conclusion needs a retained row. -/
theorem fixed (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples (n+1) Q) (big : ∀ q ∈ Q, 34 ≤ q)
    (hP : P ⊆ range Y) (pos : ∀ p ∈ P, 0 < width l k p)
    (D : Data (n+1)) (rule : HonestRows P Q h ν l k D)
    (hh : 65536 ≤ h) (card : n+1 = 2*h) :
    ∃ B : Finset ℕ, B ⊆ range Y ∧
    (B.card:ℝ) ≤ 69 * exp (-√(h:ℝ)/2) * (Y+(twist m:ℝ)) ∧
    ∀ p ∈ range Y, p ∉ B →
      Band m h p ∧ Band m h (l*(p:ℤ)+k) ∧
      (p ∈ good P l k h m → h ≤ 20*(D m p).rank) := by
  let A := far Y h m.toFinset (first ν l k m)
  let C := far Y h m.toFinset (second ν l k m)
  let T := low P l k h D m
  have a : A ⊆ range Y := filter_subset _ _
  have c : C ⊆ range Y := filter_subset _ _
  have d : T ⊆ range Y :=
    (filter_subset _ _).trans ((filter_subset _ _).trans hP)
  refine ⟨A ∪ C ∪ T,union_subset (union_subset a c) d,?_,?_⟩
  · have b := both ν z.pool old hm big
    have e : m.toFinset.card = 2*h := (List.toFinset_card_of_nodup
      (pairwise_distinct z.pool.basic hm)).trans (((mem_tuples _ _ _).mp hm).1.trans card)
    have w : 0 < h := by omega
    have q : (A ∪ C ∪ T).card ≤ A.card + C.card + T.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    refine (Nat.cast_le.mpr q).trans ?_
    rw [Nat.cast_add,Nat.cast_add]
    have v := (rank_tail z old hm big hP pos D rule hh card).trans
      (mul_le_mul_of_nonneg_right (pay_low hh) (by positivity))
    refine (add_le_add (add_le_add (band w e b.1) (band w e b.2)) v).trans_eq ?_
    unfold twist modulus
    ring
  intro p hp hx
  have u := sides z.pool hm ν l k p
  have v : p ∉ A ∧ p ∉ C ∧ p ∉ T := by
    simp only [mem_union,not_or] at hx
    exact
      ⟨hx.1.1,hx.1.2,hx.2⟩
  unfold Band
  rw [←u.1,←u.2]
  exact ⟨lt_of_not_ge (fun e => v.1 (mem_filter.mpr ⟨hp,e⟩)),
    lt_of_not_ge (fun e => v.2.1 (mem_filter.mpr ⟨hp,e⟩)),
    fun t => le_of_not_gt (fun e => v.2.2 (mem_filter.mpr ⟨t,e⟩))⟩

#print axioms fixed
end FourSelmer.Diag.Window
