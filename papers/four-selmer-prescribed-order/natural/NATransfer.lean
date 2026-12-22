import NYFibre
import NRTransfer

/-! Smith II is requested directly for global quadratic characters
at a fixed, globally represented local tuple and in ramification height.
Only realized tuples occur, so no simultaneous local realization hypothesis
is needed. -/
open FourSelmer.Sieve FourSelmer.Walk
noncomputable section
open scoped Classical
namespace FourSelmer.Character

def Second (B : ℕ) (f : X ℚ → Path) (c : ℝ) : Prop :=
  ∀ t : Tuple B, (∃ χ, tuple B χ = t) → ∃ b : Bool, OnCell (fibre B t) f b.toNat c

variable {B : ℕ} {c : ℝ} {f : X ℚ → Path}

lemma cell_error (L : Level B) (s : Second B f c) (i : Index) :
    ∃ b : Bool, i ∈ cells B →
      OnCell (cluster B i) (((f ∘ indexed) ∘ value) ∘ row i) b.toNat c := by
  by_cases h : i ∈ cells B
  · obtain ⟨χ,t⟩ := hits L h
    obtain ⟨b,e⟩ := s (tuple B χ) ⟨χ,rfl⟩
    refine ⟨b,fun _ => ?_⟩
    filter_upwards [e] with Y hY
    rw [l1_fibre L t] at hY
    exact hY
  exact ⟨false,fun g => (h g).elim⟩

theorem citations (L : Level B) (s : Second B f c)
    (z : Change.Qualitative (f ∘ indexed)) :
    ∃ b : Change.Parity, Change.Inputs B b (f ∘ indexed) c := by
  choose b hb using cell_error L s
  exact ⟨b,hb,z⟩

#print axioms citations
end FourSelmer.Character
