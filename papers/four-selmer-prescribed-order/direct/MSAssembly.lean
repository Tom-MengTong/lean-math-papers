import MSRules
import MSPrepare
import MSData

/-! Existence of the actual frames. A caller can also supply specific
frames, for example when testing a function of the two inner blocks. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {P Q : Finset ℕ}
  {τ : QFinPlaces} {σ : QRealPlace} {D : Data (n+1)}

def ClassicalAt (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (r h : ℕ) : Prop :=
  ∀ m p, Input P Q r h l k m p → ∀ [_he : (model ν l k p (twist m)).IsElliptic],
    FirstOn τ σ ν l k p (twist m)

/-- Each matrix is the restriction of the full pairing, in the named
basis. No sign formula on integer points or matrix blocks is included. -/
def Realized (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∀ [_he : (model ν l k p (twist m)).IsElliptic],
      ∃ f : Coordinates τ σ ν l k n p m, f.Named ∧ f.Comparison ∧ D m p = f.frame

theorem realize (z : Scope P Q l k h)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (L : HypothesisL τ σ ν l k P Q (n+1))
    (G : ClassicalAt τ σ ν l k P Q (n+1) h) :
    ∃ D : Data (n+1), Realized τ σ ν l k P Q h D := by
  have row (m p) (e : Input P Q (n+1) h l k m p) :
      ∃ f : Coordinates τ σ ν l k n p m, ∀ [_he : (model ν l k p (twist m)).IsElliptic],
        f.Named ∧ f.Comparison := by
    have size := s _ e.1 _ e.2.1
    have := size.nonsingular ν
    obtain ⟨f,hf⟩ := prepare_coordinates size (pairwise_distinct z.pool.basic e.1)
      ((mem_tuples _ _ _).mp e.1).1 (L m e.1 p e.2.1 e.2.2.1 e.2.2.2.1) (G _ _ e)
    exact ⟨f,fun {_} => hf⟩
  choose f hf using row
  refine ⟨fun m p => if e : Input P Q (n+1) h l k m p then (f m p e).frame
    else ⟨n+1,n+1,(OrderIso.refl _).toOrderEmbedding,(OrderIso.refl _).toOrderEmbedding,0⟩,?_⟩
  exact fun m p e {_} => ⟨f m p e,(hf m p e).1,(hf m p e).2,dite_eq_left e⟩

theorem Realized.rules (H : Realized τ σ ν l k P Q h D)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m)) :
    HonestRows P Q h ν l k D ∧
    (∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
      (D m p).records (realRow (rational τ σ) ν l k p (twist m))) := by
  constructor
  · intro m p e
    have size := s _ e.1 _ e.2.1
    have := size.nonsingular ν
    obtain ⟨f,N,C,E⟩ := H _ _ e
    rw [E]
    obtain ⟨I,M⟩ := Coordinates.toRules size N C
    exact ⟨f.aligned,I,M⟩
  · intro m hm p hp hr
    have size := s _ hm _ hp
    have := size.nonsingular ν
    obtain ⟨f,_,_,E⟩ := H _ _ ⟨hm,hp,hr⟩
    rw [E]
    exact f.record size

#print axioms realize
#print axioms Realized.rules
end FourSelmer.Pick
