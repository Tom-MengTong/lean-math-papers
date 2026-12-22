import CVAssemble

/-! Hypotheses on an affine sample. The local decomposition is only
imposed on coprime rows satisfying the span condition, as in §2. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h : ℕ} {l k : ℤ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}
    {P Q : Finset ℕ}

def HypothesisL (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m ∈ tuples r Q, ∀ p ∈ P, (twist m).Coprime (p * affineValue l k p) →
    Spans (affineValue l k p) m → ∀ [_he : (model ν l k p (twist m)).IsElliptic],
      LocalL τ σ ν l k p m

def ComparisonInput (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m ∈ tuples r Q, ∀ p ∈ P, ∀ [_he : (model ν l k p (twist m)).IsElliptic],
    PolarAt τ σ ν l k p m

theorem build_marks (z : Scope P Q l k h)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (L : HypothesisL τ σ ν l k P Q (n+1))
    (G : ComparisonInput τ σ ν l k P Q (n+1)) :
    ∃ f : Marks (rational τ σ) ν l k (n+1) h P Q, GeometricRows f := by
  have row (m p) (e : Input P Q (n+1) h l k m p) :
      ∃ f : MarkQ τ σ ν l k n p m, ∀ [_he : (model ν l k p (twist m)).IsElliptic],
        f.Named ∧ f.ClassicalFormula := by
    obtain ⟨hm,hp,hc,ha,_⟩ := e
    have size := s _ hm _ hp
    have := size.nonsingular ν
    have nd := pairwise_distinct z.pool.basic hm
    obtain ⟨f,hf⟩ := mark_of_full size nd ((mem_tuples _ _ _).mp hm).1
      (L m hm p hp hc ha) (G m hm p hp)
    exact ⟨f,fun {_} => hf⟩
  choose f hf using row
  exact ⟨f,fun m p e {_} => hf m p e⟩

#print axioms build_marks
end FourSelmer.Pick
