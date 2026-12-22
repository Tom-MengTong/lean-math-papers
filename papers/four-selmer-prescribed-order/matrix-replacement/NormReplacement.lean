import SourceBatches
open FourSelmer.NormGrid
open Finset Real Filter FourSelmer.Replace FourSelmer.Sample
noncomputable section
namespace FourSelmer.Chart
variable {n h : ℕ} {X Y : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ}

def NormData (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ)
    (h : ℕ) (X Y C0 : ℝ) : Prop :=
  ∀ i v, v ≠ 0 → ∃ C : Cut (n+1) h, ∀ y, ∀ r ∈ tuples n Q,
    ∃ w : Trace y, Compatible P Q G D t i v C y r w ∧
      ∀ e : Column y, Nonempty (One w e Q X Y C0) ∨ Nonempty (Two w e Q X Y)

lemma NormData.lifts {C0 : ℝ} (H : NormData P Q G D t h X Y C0) (S : Scale X h Q)
    (L : Box.Law X h C0) : Lifts P Q G D t h X Y := by
  intro i v hv
  obtain ⟨C,H⟩ := H i v hv
  refine ⟨C,fun y r hr => ?_⟩
  obtain ⟨w,hc,hi⟩ := H y r hr
  refine ⟨w,hc,fun e => ?_⟩
  rcases hi e with ho|hd
  · exact ho.elim fun o => o.provides L S
  · exact hd.elim fun d => d.provides S

/-- The only counting estimate required on the norm sets is the
common-term estimate on the quadric. The one-source case uses
the proved conic rectangle bound, including all moving moduli. -/
theorem from_norm_data {C0 : ℝ} (hc : 0 < C0) {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) (x : ℕ → ℕ → Row),
      Matches P Q G D t x 0 l k → NormData P Q G D t h X (A*X) C0 →
      labeledGap P (twists (n+1) Q) 0 l k t x
        ((C/(log X)^r + charge P Q G D) * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_integer_counts hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  have a := classes_allowed (M:=8 * ∏ b ∈ B, b) (dvd_mul_right _ _) B
  filter_upwards [H,scale_of_window a hk hu,Box.law hk hu hc] with X h s law
  intro m Q n hn P l k ha G D t x hm hl
  exact h n hn P l k ha G D t x hm (hl.lifts s law)

#print axioms from_norm_data
end FourSelmer.Chart
