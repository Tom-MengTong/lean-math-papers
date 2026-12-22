import NDSides
open Finset Real FourSelmer.Fibers FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

structure LocalOrder (A : ℝ) (h : ℕ) (P D : Finset ℕ) (x : ℕ → ℕ → Row)
    (t : ℕ → ℕ) (ε : ℝ) : Prop where
  full : LocalLaw A h (P ×ˢ D) (fun y => x y.1 y.2) (fun y => t y.1)
  fixedPrime : Most A h P D x (fun i _ => t i) ε
  fixedTwist : Most A h D P (fun j i => x i j) (fun _ => t) ε

variable {P D P' D' : Finset ℕ} {h n : ℕ} {A C ε : ℝ}
  {x : ℕ → ℕ → Row} {t : ℕ → ℕ}

lemma count_eq (h : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) :
    countHigh h P t = (badLabels h P t).card := by
  rw [countHigh,badLabels,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma product_count (h : ℕ) (P D : Finset ℕ) (t : ℕ → ℕ) :
    countHigh h (P ×ˢ D) (fun y => t y.1) = (badLabels h P t).card * (D.card:ℝ) := by
  rw [←count_eq,countHigh,countHigh,sum_product,sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  change (∑ _ ∈ D, if high h (t i) then (1:ℝ) else 0) = _
  rw [sum_const,nsmul_eq_mul,mul_comm (D.card:ℝ)]

theorem local_order (H : Accurate A h) (hh : 40 ≤ h) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (hp' : 0 < P'.card) (hd' : 0 < D'.card)
    (hv : ∀ i ∈ P, ∀ j ∈ D, (x i j).valid)
    (ht : ∀ i ∈ P, 1 ≤ t i)
    (gap : groupGap P D x (fun i _ => t i) h C) (hc : 0 ≤ C)
    (cost : C ≤ box h (allowance A n) P'.card D'.card)
    (hu : ((badLabels h P' t).card:ℝ) ≤ saving h (goal A+n)*P'.card)
    (he : 2*saving h n ≤ ε) : LocalOrder A h P' D' x t ε := by
  have u : countHigh h P' t ≤ saving h (goal A)*P'.card := by
    rw [count_eq]
    exact hu.trans (mul_le_mul_of_nonneg_right
      (saving_down H.pos (Nat.le_add_right _ _)) (by positivity))
  have d : ∀ i ∈ P', ∀ j ∈ D', (x i j).valid := fun i e j f => hv i (hp e) j (hd f)
  have f : ∀ i ∈ P', ∀ _ ∈ D', 1 ≤ t i := fun i e _ _ => ht i (hp e)
  constructor
  · refine rectangle (n:=n) (t:=fun i _ => t i) (x:=x) H hp hd hp' hd' d f gap cost ?_
    rw [product_count,←count_eq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right u (by positivity)
  · refine sides (n:=n) (x:=x) (t:=fun i _ => t i) H hh hp hd hd' d f gap hc cost
      (U:=badLabels h P' t) (filter_subset _ _) ?_ ?_ he
    · exact hu.trans (mul_le_mul_of_nonneg_right
        (saving_down H.pos (Nat.le_add_left _ _)) (by positivity))
    intro i e v
    have a : ¬high h (t i) := fun l => v (mem_filter.mpr ⟨e,l⟩)
    change countHigh h D' (fun _ => t i) ≤ _
    simp only [countHigh,ite_eq_right a,sum_const_zero]
    exact mul_nonneg (saving_pos H.pos _).le (Nat.cast_nonneg _)
  · refine sides (n:=n) (x:=fun j i => x i j) (t:=fun _ => t) H hh hd hp hp' (fun j w i e => d i e j w)
      (fun _ _ i e => ht i (hp e)) gap.flip hc ?_
      (U:=∅) (empty_subset _) ?_ (fun _ _ _ => u) he
    · exact cost.trans_eq (box_swap _ _ _ _)
    · rw [card_empty,Nat.cast_zero]
      exact mul_nonneg (saving_pos H.pos _).le (Nat.cast_nonneg _)

#print axioms local_order
end FourSelmer.Gaussian
