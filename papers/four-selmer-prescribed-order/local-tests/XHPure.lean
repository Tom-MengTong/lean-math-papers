import XHRead

/-! Certified quotient presentations. The input matrix is a form
in a labelled basis of the entire quotient of two-Selmer by rational
two-torsion. It is tested as a pullback, without sign constraints. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def PureMatrix {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (p : ℕ) (m : List ℕ) (d : Frame (n+1))
    [(model ν l k p (twist m)).IsElliptic] : Prop :=
  Aligned (width l k p) p (affineValue l k p) m d ∧
  ∃ (f : Atlas τ σ ν l k p m d)
    (π : Two (model ν l k p (twist m)) τ σ →ₗ[F] Space d.a d.b),
      (∀ v, π (f.map v) = v) ∧
      (∀ x, π x = 0 ↔ x ∈ torsionPart _ τ σ) ∧
      ∀ x y, fullValue ν l k p (twist m) x y = d.B.val (π x) (π y)

def PureData {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool)
    (l k : ℤ) (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∃ _he : (model ν l k p (twist m)).IsElliptic, PureMatrix τ σ ν l k p m (D m p)

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} {D : Data (n+1)}

theorem PureMatrix.read [(model ν l k p (twist m)).IsElliptic]
    (r : PureMatrix τ σ ν l k p m d) : FullRead τ σ ν l k p m d := by
  obtain ⟨a,f,π,e,_,b⟩ := r
  refine ⟨a,f,fun x y => ?_⟩
  rw [b,e,e]

theorem pure_iff (z : Scope P Q l k h) (old : Place.Old Q l k)
    (S : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (R : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m)
    (G : FullSample τ σ ν l k P Q (n+1) h) :
    PureData τ σ ν l k P Q h D ↔ TangentData τ σ ν l k P Q h D := by
  constructor
  · intro r m p i
    obtain ⟨he,e⟩ := r m p i
    exact ⟨he,(fullRead_iff z old i.2.1 i.1 (S _ i.1 _ i.2.1)
      (R _ i.1 _ i.2.1)).mp e.read⟩
  intro t m p i
  obtain ⟨he,g⟩ := t m p i
  obtain ⟨f⟩ := g.atlas
  exact ⟨he,g.layout,f,Atlas.full_projection z old i.2.1 i.1 (S _ i.1 _ i.2.1)
    (R _ i.1 _ i.2.1) (G m p i).1 g f⟩

#print axioms PureMatrix.read
#print axioms pure_iff
end FourSelmer.Pick
