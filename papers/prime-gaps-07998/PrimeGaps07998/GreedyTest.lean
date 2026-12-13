import PrimeGaps07998.GreedySize

/-! Keep the parity and the height of the opposite prefix. An unlimited
number of small primes shares a single opposite prefix on each side. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset
variable {A B Q : Finset ℕ} {L : ℝ}

def price (A : Finset ℕ) (p : ℕ) :=
  level (before A p) + Envelope.cutoff * Height.cost p

def test (L : ℝ) (A : Finset ℕ) (p : ℕ) (Q : Finset ℕ) :=
  (before A p).card % 2 = Q.card % 2 → price A p ≤ scale L - level Q

def bigTests (L : ℝ) (A B : Finset ℕ) :=
  ∀ p ∈ large L A, test L A p (before (large L B) p)

def tinyTests (L : ℝ) (A Q : Finset ℕ) :=
  ∀ p ∈ tiny L A, test L A p Q

def checks (L : ℝ) (A B : Finset ℕ) :=
  bigTests L A B ∧ tinyTests L A B ∧ bigTests L B A ∧ tinyTests L B (large L A)

theorem one_test (h : Disjoint A B) (L : ℝ) (p : ℕ) :
    (turn true (before (A ∪ B) p).card = true →
      level (before (A ∪ B) p)+Envelope.cutoff*Height.cost p ≤ scale L) ↔
      test L A p (before B p) := by
  have hd := prefix_disjoint h p
  rw [before_join,card_union_of_disjoint hd, level_join hd]
  have he (m n : ℕ) : turn true (m+n) = true ↔ m%2 = n%2 := by
    simp [turn]
    omega
  rw [he,test,price]
  exact imp_congr_right fun _ => by constructor <;> intro <;> linarith

theorem columns (h : Disjoint A B) (L : ℝ) :
    Good true (scale L) (A ∪ B) ↔
    (∀ p ∈ A, test L A p (before B p)) ∧ (∀ p ∈ B, test L B p (before A p)) := by
  have ht (p : ℕ) := one_test h.symm L p
  simp only [union_comm B A] at ht
  constructor
  · intro hg
    exact ⟨fun p hp => (one_test h L p).mp (hg p (mem_union_left _ hp)),
      fun p hp => (ht p).mp (hg p (mem_union_right _ hp))⟩
  · rintro ⟨ha,hb⟩ p hp
    exact (mem_union.mp hp).elim (fun hq => (one_test h L p).mpr (ha p hq))
      (fun hq => (ht p).mpr (hb p hq))

theorem column_tests (h : ∀ p ∈ tiny L A, before B p = Q) :
    (∀ p ∈ A, test L A p (before B p)) ↔ bigTests L A B ∧ tinyTests L A Q := by
  constructor
  · intro ht
    constructor
    · intro p hp
      obtain ⟨ha,hb⟩ := large_mem.mp hp
      rw [← large_above hb B]
      exact ht p ha
    · intro p hp
      rw [← h p hp]
      exact ht p (tiny_mem.mp hp).1
  · rintro ⟨hbig,htiny⟩ p hp
    rcases le_or_gt (Height.cost p) (0.001*L) with hl|hl
    · have ht := tiny_mem.mpr ⟨hp,hl⟩
      rw [h p ht]
      exact htiny _ ht
    · rw [large_above hl B]
      exact hbig _ (large_mem.mpr ⟨hp,hl⟩)

theorem Active.checks_iff (h : Active L A B) :
    Good true (scale L) (A ∪ B) ↔ checks L A B := by
  rw [columns h.sep,column_tests (Q:=B) (fun _ hp => h.tiny_left hp),
    column_tests (Q:=large L A) (fun _ hp => h.tiny_right hp),checks,and_assoc]

def parityTest (i : ℕ) (L : ℝ) (A Q : Finset ℕ) :=
  Q.card % 2 = i → ∀ p ∈ (tiny L A).filter (fun p => (before A p).card % 2 = i),
     price A p ≤ scale L - level Q

theorem tiny_iff : tinyTests L A Q ↔ parityTest 0 L A Q ∧ parityTest 1 L A Q := by
  have f (h : tinyTests L A Q) (i : ℕ) : parityTest i L A Q := by
    intro he p hp
    obtain ⟨hm,ht⟩ := mem_filter.mp hp
    exact h _ hm (ht.trans he.symm)
  refine ⟨fun h => ⟨f h 0,f h 1⟩,?_⟩
  rintro ⟨h₀,h₁⟩ p hp he
  rcases (show Q.card % 2 = 0 ∨ Q.card % 2 = 1 by omega) with h|h
  · exact h₀ h _ (mem_filter.mpr ⟨hp,he.trans h⟩)
  · exact h₁ h _ (mem_filter.mpr ⟨hp,he.trans h⟩)

end PrimeGaps.Rosser
