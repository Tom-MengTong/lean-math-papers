import GridModel
open Finset Real Filter FourSelmer.Replace FourSelmer.Sample
noncomputable section
namespace FourSelmer.Chart
variable {n h : ℕ} {X Y : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ}

def Lifts (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ)
    (h : ℕ) (X Y : ℝ) : Prop :=
  ∀ i v, v ≠ 0 → ∃ C : Cut (n+1) h, ∀ y, ∀ r ∈ tuples n Q,
    ∃ w : Trace y, Compatible P Q G D t i v C y r w ∧ Grid.IntegerInputs Q X Y w

lemma Lifts.plan (H : Lifts P Q G D t h X Y) : Plan P Q G D t h X Y := by
  intro i v hv
  obtain ⟨C,H⟩ := H i v hv
  refine ⟨C,fun y r hr => ?_⟩
  obtain ⟨w,hc,hi⟩ := H y r hr
  exact ⟨w,hc,Grid.extends_of_integer hi hc.moving_le⟩

/-- No replacement estimate on prime sums occurs in the assumptions.
Integer counts, not conditioned on primality, suffice. -/
theorem from_integer_counts {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) (x : ℕ → ℕ → Row),
      Matches P Q G D t x 0 l k → Lifts P Q G D t h X (A*X) →
      labeledGap P (twists (n+1) Q) 0 l k t x
        ((C/(log X)^r + charge P Q G D) * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := weight_from_matrices hb hk hu hA r
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with X h
  intro m Q n hn P l k ha G D t x hm hl
  exact h n hn P l k ha G D t x hm (hl.plan.directions hm.subset)

#print axioms from_integer_counts
end FourSelmer.Chart
