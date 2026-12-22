import MXSamples

/-! Only the occurrence half of (L) is used in this section. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {P Q : Finset ℕ}
  {τ : QFinPlaces} {σ : QRealPlace}

def Occurrences (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (n h : ℕ) : Prop :=
  ∀ m p, Input P Q n h l k m p → ∀ [_he : (model ν l k p (twist m)).IsElliptic],
    Occurs τ σ ν l k p m

theorem HypothesisL.occurrences (L : HypothesisL τ σ ν l k P Q n) :
    Occurrences τ σ ν l k P Q n h :=
  fun m p i {_} => (L m i.1 p i.2.1 i.2.2.1 i.2.2.2.1).occurs

theorem ClassicalAt.tangents (G : ClassicalAt τ σ ν l k P Q n h) :
    TangentsAt τ σ ν l k P Q n h := by
  intro m p i he
  obtain ⟨D,H⟩ := G _ _ i
  exact ⟨D.B,H⟩

theorem partial_exists (z : Scope P Q l k h)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (L : Occurrences τ σ ν l k P Q (n+1) h)
    (G : TangentsAt τ σ ν l k P Q (n+1) h) :
    ∃ D : Data (n+1), Restricted τ σ ν l k P Q h D := by
  have row (m p) (e : Input P Q (n+1) h l k m p) :
      ∃ f : PartialDescent τ σ ν l k n p m, ∀ [_he : (model ν l k p (twist m)).IsElliptic],
        f.Named ∧ f.Comparison := by
    have size := s _ e.1 _ e.2.1
    have := size.nonsingular ν
    obtain ⟨B,H⟩ := G _ _ e
    obtain ⟨f,hf,rfl⟩ := restrict_pairing n size (pairwise_distinct z.pool.basic e.1) (L _ _ e) B
    exact ⟨f,fun {_} => ⟨hf,H⟩⟩
  choose f hf using row
  refine ⟨fun m p => if e : Input P Q (n+1) h l k m p then (f m p e).frame
    else ⟨n+1,n+1,(OrderIso.refl _).toOrderEmbedding,(OrderIso.refl _).toOrderEmbedding,0⟩,?_⟩
  exact fun m p e {_} => ⟨f m p e,(hf m p e).1,(hf m p e).2,dite_eq_left e⟩

#print axioms HypothesisL.occurrences
#print axioms ClassicalAt.tangents
#print axioms partial_exists
end FourSelmer.Pick
