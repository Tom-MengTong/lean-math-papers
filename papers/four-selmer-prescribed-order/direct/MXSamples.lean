import MXLocal
import MXRules

/-! Existence and uniqueness of the restrictions on the stipulated
divisor subspaces. Unlike a full marking these need no radical theorem
or exhaustion of the pure 2-Selmer group. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n h p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {P Q : Finset ℕ}
  {τ τ' : QFinPlaces} {σ σ' : QRealPlace} {D D' : Data (n+1)}

def TangentsAt (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (n h : ℕ) : Prop :=
  ∀ m p, Input P Q n h l k m p → ∀ [_he : (model ν l k p (twist m)).IsElliptic],
    ∃ B : forms F (Two (model ν l k p (twist m)) τ σ),
      Tangent (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
        (W:=model ν l k p (twist m)) (τ:=τ) (σ:=σ) B

def Restricted (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∀ [_he : (model ν l k p (twist m)).IsElliptic],
      ∃ f : PartialDescent τ σ ν l k n p m, f.Named ∧ f.Comparison ∧ D m p = f.frame

theorem Realized.restricted (H : Realized τ σ ν l k P Q h D) :
    Restricted τ σ ν l k P Q h D := by
  intro m p i he
  obtain ⟨f,N,C,E⟩ := H _ _ i
  exact ⟨⟨f.mark.sectionMap,f.pair.B⟩,N,C,E⟩

theorem Restricted.rules (H : Restricted τ σ ν l k P Q h D)
    (i : Input P Q (n+1) h l k m p) (s : RowSize l k p (twist m)) :
    Honest ν l k p m (D m p) := by
  have := s.nonsingular ν
  obtain ⟨f,N,C,E⟩ := H _ _ i
  rw [E]
  obtain ⟨I,M⟩ := PartialDescent.toRules s N C
  exact ⟨f.aligned,I,M⟩

theorem Restricted.unique (H : Restricted τ σ ν l k P Q h D)
    (K : Restricted τ' σ' ν l k P Q h D')
    (z : Scope P Q l k h) (old : Place.Old Q l k)
    (s : RowSize l k p (twist m)) (i : Input P Q (n+1) h l k m p) :
    D m p = D' m p := by
  have := s.nonsingular ν
  obtain ⟨f,_,_,E⟩ := H _ _ i
  obtain ⟨g,_,_,E'⟩ := K _ _ i
  have u := (H.rules i s).products z old i.2.1 i.1
  have v := (K.rules i s).products z old i.2.1 i.1
  rw [E] at u ⊢
  rw [E'] at v ⊢
  exact congrArg (lay _ _ _ _ _) (u.unique v)

#print axioms Realized.restricted
#print axioms Restricted.unique
end FourSelmer.Pick
