import DiagramScore

/-! The replacement bound from pointwise marked forms. This theorem
demands no hypotheses about partitions, exposed information, subsequent
entries, Fourier coefficients, dimension shifts or label counts. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.Sample FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section

theorem from_diagram {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (surf : Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, 1 < affineValue l k p) →
      ∀ (D : Data (n+1)) (x : ℕ → ℕ → Row) (a : ReadingTable) (c : CrossTable),
      Diagram P Q l k h D a c →
      (∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
        (D m p).records (x p (twist m))) →
      labeledGap P (twists (n+1) Q) 0 l k (width l k) x
        ((C/(log X)^r + charge P Q (good P l k h) D) *
          ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_entries (both:=True) hb hk hu hA (fun _ => surf) r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA] with X h z
  intro m Q n hn P l k ha u low high D x a c f hx
  have s := scope z ha u low (Q:=Q) rfl
  have pos : ∀ p ∈ P, 0 < width l k p :=
    fun p hp => card_pos.mpr (Nat.nonempty_primeFactors.mpr (high _ hp))
  exact h n hn P l k ha u low _ D _ x (f.matches s pos x hx) (f.entries s pos z.hh)

#print axioms from_diagram
end
end FourSelmer.Pick
