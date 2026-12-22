import NDBudget

/-! The exceptional set is chosen before the target order.
Both orientations of a rectangle use the same estimate. -/
open Finset Real FourSelmer.Fibers FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

variable {I J : Type} {P P' : Finset I} {D D' : Finset J}
  {x : I → J → Row} {t : I → J → ℕ} {h n : ℕ} {A C ε : ℝ}

def Most (A : ℝ) (h : ℕ) (P : Finset I) (D : Finset J) (x : I → J → Row)
    (t : I → J → ℕ) (ε : ℝ) : Prop :=
  ∃ W : Finset I, W ⊆ P ∧ (W.card:ℝ) ≤ ε*P.card ∧
    ∀ i ∈ P, i ∉ W → LocalLaw A h D (x i) (t i)

theorem sides (H : Accurate A h) (hh : 40 ≤ h) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (hd' : 0 < D'.card)
    (hv : ∀ i ∈ P', ∀ j ∈ D', (x i j).valid)
    (ht : ∀ i ∈ P', ∀ j ∈ D', 1 ≤ t i j)
    (gap : groupGap P D x t h C) (hc : 0 ≤ C)
    (cost : C ≤ box h (allowance A n) P'.card D'.card)
    {U : Finset I} (hub : U ⊆ P') (hu : (U.card:ℝ) ≤ saving h n*P'.card)
    (good : ∀ i ∈ P', i ∉ U → countHigh h D' (t i) ≤ saving h (goal A)*D'.card)
    (he : 2*saving h n ≤ ε) :
    Most A h P' D' x t ε := by
  classical
  obtain ⟨W,w,g,q⟩ := gap.fixed hp hd hc (saving h (goal A)*D'.card)
  have d : 0 < (D'.card:ℝ) := by exact_mod_cast hd'
  have z := budget hh (by positivity) d hc cost g
  refine ⟨W ∪ U,union_subset w hub,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le W U)).trans ?_
    rw [Nat.cast_add]
    linarith only [hu,z,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) P'.card)]
  intro i h' v
  have a := not_or.mp (mt mem_union.mpr v)
  exact local_of_sum H hd' (hv i h') (ht i h') (good i h' a.2) (q i h' a.1)

theorem rectangle (H : Accurate A h) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (hp' : 0 < P'.card) (hd' : 0 < D'.card)
    (hv : ∀ i ∈ P', ∀ j ∈ D', (x i j).valid)
    (ht : ∀ i ∈ P', ∀ j ∈ D', 1 ≤ t i j)
    (gap : groupGap P D x t h C)
    (cost : C ≤ box h (allowance A n) P'.card D'.card)
    (good : countHigh h (P' ×ˢ D') (fun y => t y.1 y.2) ≤
      saving h (goal A)*(P'.card*D'.card:ℝ)) :
    LocalLaw A h (P' ×ˢ D') (fun y => x y.1 y.2) (fun y => t y.1 y.2) := by
  refine local_of_sum H (by rw [card_product];positivity) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    exact hv i (mem_product.mp hij).1 j (mem_product.mp hij).2
  · rintro ⟨i,j⟩ hij
    exact ht i (mem_product.mp hij).1 j (mem_product.mp hij).2
  · rwa [card_product,Nat.cast_mul]
  intro u hu
  rw [sum_product,card_product,Nat.cast_mul]
  exact (norm_sum_le _ _).trans (((gap u hu).rows hp hd).trans
    (cost.trans (box_le H.pos (by positivity) (by positivity) (by unfold allowance;omega))))

#print axioms sides
#print axioms rectangle
end FourSelmer.Gaussian
