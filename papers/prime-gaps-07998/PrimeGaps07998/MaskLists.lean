import PrimeGaps07998.GreedySize
import PrimeGaps07998.MaskQuantifier

/-! Comparing a label with all labels in an arbitrarily long list,
and reading a full prefix of a bounded list of the opposite column. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Masks.Thin
open Rosser Finset
variable {ι α β : Type} {k : ℕ}

theorem prices (T : ι → α → Finset ℕ) (f : ι → α → ℕ → ℝ) (g : ι → β → ℝ) :
    Thin (fun i x y => ∀ p ∈ T i x, f i x p ≤ g i y) := by
  classical
  let price (i : ι) (x : α) := if h : (T i x).Nonempty then
    (T i x).sup' h (f i x) else 0
  refine ((left (fun i x => (T i x).Nonempty)).imp (Thin.le price g)).congr ?_
  intro i x y
  by_cases h : (T i x).Nonempty
  · simp only [price,h,dite_true,true_implies,sup'_le_iff]
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem separated (T : ι → α → Finset ℕ) (U : ι → β → Finset ℕ) :
    Thin (fun i x y => ∀ p ∈ T i x, ∀ q ∈ U i y, p < q) := by
  let lo (i : ι) (y : β) := if h : (U i y).Nonempty then (U i y).min' h else 0
  refine ((right (fun i y => (U i y).Nonempty)).imp
    (prices T (fun _ _ p => ((p+1:ℕ):ℝ)) (fun i y => (lo i y:ℝ)))).congr ?_
  intro i x y
  by_cases h : (U i y).Nonempty
  · simp only [lo,h,dite_true,true_implies,Nat.cast_le]
    exact ⟨fun H p hp _ hq => lt_of_lt_of_le (H p hp) (min'_le _ _ hq),
      fun H p hp => H p hp _ (min'_mem _ _)⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem readBefore {U : ι → β → Finset ℕ} (hu : ∀ i y, (U i y).card ≤ k)
    (r : ι → α → ℕ) (F : ι → α → β → Finset ℕ → Prop)
    (hf : Thin (fun i x (y : β × Finset ℕ) => F i x y.1 y.2)) :
    Thin (fun i x y => F i x y (before (U i y) (r i x))) := by
  have he : Thin (fun i x (y : β × Finset ℕ) =>
      ∀ q ∈ U i y.1, r i x < q ↔ q ∈ y.2) := by
    exact allRight (S:=fun i (y : β × Finset ℕ) => U i y.1)
      (F:=fun i x y q => r i x < q ↔ q ∈ y.2) (fun i y => hu i y.1)
      ((natLT r (fun _ (z : (β × Finset ℕ) × ℕ) => z.2)).iff (right (fun _ (z : (β × Finset ℕ) × ℕ) => z.2 ∈ z.1.2)))
  have hc (i : ι) (y : β) : (U i y).powerset.card ≤ 2^k := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (hu _ _)
  refine (allRight (S:=fun i y => (U i y).powerset)
    (F:=fun i x y V => (∀ q ∈ U i y, r i x < q ↔ q ∈ V) → F i x y V)
    hc (he.imp hf)).congr ?_
  intro i x y
  constructor
  · intro h
    apply h _ (mem_powerset.mpr (before_sub _ _))
    intro q hq
    simp only [mem_before,hq,true_and]
  · intro h T ht e
    have eq : T = before (U i y) (r i x) := by
      ext q
      rw [mem_before]
      exact ⟨fun hq => ⟨mem_powerset.mp ht hq,(e _ (mem_powerset.mp ht hq)).mpr hq⟩,
        fun hq => (e _ hq.1).mp hq.2⟩
    rwa [eq]

end PrimeGaps.Masks.Thin
