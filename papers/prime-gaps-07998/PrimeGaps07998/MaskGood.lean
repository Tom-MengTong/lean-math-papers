import PrimeGaps07998.MaskActive
import PrimeGaps07998.GreedyTest

/-! A fixed Boolean formula for the exact Rosser support, after the
greedy split. No prime multiplicity, parity or order condition is relaxed. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset Masks
variable {α β : Type} {S : ℝ → α → Finset ℕ} {T : ℝ → β → Finset ℕ} {k : ℕ}

theorem thin_test (S : ℝ → α → Finset ℕ) (r : ℝ → α → ℕ) (T : ℝ → β → Finset ℕ) :
    Thin (fun L x y => test L (S L x) (r L x) (T L y)) :=
  (Thin.natEq (fun L x => (before (S L x) (r L x)).card % 2)
    (fun L y => (T L y).card % 2)).imp
    (Thin.le (fun L x => price (S L x) (r L x)) (fun L y => scale L - level (T L y)))

theorem thin_big (hs : ∀ L x, (large L (S L x)).card ≤ k)
    (ht : ∀ L y, (large L (T L y)).card ≤ k) :
    Thin (fun L x y => bigTests L (S L x) (T L y)) := by
  apply Thin.allLeft
    (F:=fun L x y p => test L (S L x) p (before (large L (T L y)) p)) hs
  refine Thin.readBefore ht (fun _ (u : α × ℕ) => u.2)
    (fun L (u : α × ℕ) _ Q => test L (S L u.1) u.2 Q) ?_
  exact thin_test (fun L (u : α × ℕ) => S L u.1) (fun _ u => u.2)
    (fun _ (w : β × Finset ℕ) => w.2)

theorem thin_parity (i : ℕ) (S : ℝ → α → Finset ℕ) (T : ℝ → β → Finset ℕ) :
    Thin (fun L x y => parityTest i L (S L x) (T L y)) :=
  (Thin.right (fun L y => (T L y).card % 2 = i)).imp
    (Thin.prices (fun L x => (tiny L (S L x)).filter (fun p => (before (S L x) p).card % 2 = i))
      (fun L x => price (S L x)) (fun L y => scale L - level (T L y)))

theorem thin_tiny (S : ℝ → α → Finset ℕ) (T : ℝ → β → Finset ℕ) :
    Thin (fun L x y => tinyTests L (S L x) (T L y)) :=
  ((thin_parity 0 S T).both (thin_parity 1 S T)).congr fun _ _ _ => tiny_iff.symm

def tight (L : ℝ) (A B : Finset ℕ) := Active L A B ∧ Good true (scale L) (A ∪ B)

theorem thin_tight (hs : ∀ L x, (large L (S L x)).card ≤ k)
    (ht : ∀ L y, (large L (T L y)).card ≤ k) :
    Thin (fun L x y => tight L (S L x) (T L y)) := by
  have hc : Thin (fun L x y => checks L (S L x) (T L y)) :=
    (thin_big hs ht).both ((thin_tiny S T).both ((thin_big ht hs).swap.both
      (thin_tiny T (fun L x => large L (S L x))).swap))
  exact ((thin_active hs ht).both hc).congr fun _ _ _ =>
    and_congr_right fun h => h.checks_iff.symm

/-- A total extension off the two domains. It is the identity on both of them. -/
def clip (L : ℝ) (A : Finset ℕ) :=
  if (large L A).card ≤ 1242 then A else ∅

theorem clip_size (L : ℝ) (A : Finset ℕ) : (large L (clip L A)).card ≤ 1242 := by
  unfold clip
  split
  · assumption
  · simp [large]

theorem formula : Thin (fun L A B => tight L (clip L A) (clip L B)) :=
  thin_tight clip_size clip_size

end PrimeGaps.Rosser
