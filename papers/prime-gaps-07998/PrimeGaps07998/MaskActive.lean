import PrimeGaps07998.MaskLists

/-! The order of the greedy split has a fixed finite comparison
description. Small primes are not counted among the bounded lists. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset Masks
variable {A B : Finset ℕ} {L : ℝ}

theorem active_iff :
    Active L A B ↔
      (∀ p ∈ B, takeRight L B p) ∧
      ((tiny L A).Nonempty → 0.249*L ≤ level B) ∧
      (∀ p ∈ tiny L A, ∀ q ∈ B, p < q) ∧
      (∀ p ∈ large L A, ¬ takeRight L (large L B) p) := by
  constructor
  · intro h
    refine ⟨h.keep,?_,fun _ hp _ hq => h.tiny_first hp hq,?_⟩
    · rintro ⟨p,hp⟩
      exact (h.tiny_price hp).trans (level_mono (before_sub _ _))
    · intro p hp
      obtain ⟨ha,ht⟩ := large_mem.mp hp
      simpa only [takeRight,large_above ht B] using h.drop p ha
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have hd : ∀ p ∈ A, ¬ takeRight L B p := by
      intro p hp
      rcases le_or_gt (Height.cost p) (0.001*L) with ht|ht
      · have hq := tiny_mem.mpr ⟨hp,ht⟩
        have hb : before B p = B :=
          Subset.antisymm (before_sub _ _) fun _ hs => mem_before.mpr ⟨hs,h₃ _ hq _ hs⟩
        exact fun h => (h.1.trans_le (h₂ ⟨p,hq⟩)).ne (congrArg level hb)
      · unfold takeRight
        rw [large_above ht B]
        exact h₄ p (large_mem.mpr ⟨hp,ht⟩)
    exact ⟨disjoint_left.mpr (fun _ hp hq => hd _ hp (h₁ _ hq)),hd,h₁⟩

variable {α β : Type} {S : ℝ → α → Finset ℕ} {T : ℝ → β → Finset ℕ} {k : ℕ}

theorem thin_drop (hs : ∀ L x, (large L (S L x)).card ≤ k)
    (ht : ∀ L y, (large L (T L y)).card ≤ k) :
    Thin (fun L x y => ∀ p ∈ large L (S L x), ¬ takeRight L (large L (T L y)) p) := by
  apply Thin.allLeft (F:=fun L _ y p => ¬ takeRight L (large L (T L y)) p) hs
  apply Thin.neg
  refine Thin.readBefore ht (fun _ (u : α × ℕ) => u.2) (fun L (u : α × ℕ) _ b => fits L (level b) u.2) ?_
  unfold fits
  have h : Thin (fun L (u : α × ℕ) (w : β × Finset ℕ) =>
      level w.2 + Height.cost u.2 ≤ 0.250*L) := by
    refine (Thin.le (fun (_ : ℝ) (u : α × ℕ) => Height.cost u.2) (fun L (w : β × Finset ℕ) => 0.250*L-level w.2)).congr ?_
    intro L u w; constructor <;> intro <;> linarith
  exact (Thin.right (fun L (w : β × Finset ℕ) => level w.2 < 0.249*L)).both h

theorem thin_active (hs : ∀ L x, (large L (S L x)).card ≤ k)
    (ht : ∀ L y, (large L (T L y)).card ≤ k) :
    Thin (fun L x y => Active L (S L x) (T L y)) := by
  simp_rw [active_iff]
  exact (Thin.right (fun L y => ∀ p ∈ T L y, takeRight L (T L y) p)).both
    (((Thin.left (fun L x => (tiny L (S L x)).Nonempty)).imp
    (Thin.right (fun L y => 0.249*L ≤ level (T L y)))).both
    ((Thin.separated (fun L x => tiny L (S L x)) T).both (thin_drop hs ht)))

end PrimeGaps.Rosser
