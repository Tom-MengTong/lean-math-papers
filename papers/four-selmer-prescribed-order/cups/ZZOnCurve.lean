import ZZEntries
import XHRaw

/-! What it means for a supplied matrix to be the curve's own first
pairing. We allow any completion embeddings for the cup calculation.
The quotient is the full Selmer group modulo rational two-torsion. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction CasselsRelations.Arith
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def CurveMatrix {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (p : ℕ) (m : List ℕ) (d : Frame (n+1))
    [(model ν l k p (twist m)).IsElliptic] (ρ : CasselsRelations.Arith.Places) : Prop :=
  Aligned (width l k p) p (affineValue l k p) m d ∧
  ∃ (f : Atlas τ σ ν l k p m d)
    (π : Two (model ν l k p (twist m)) τ σ →ₗ[F] Space d.a d.b)
    (u : Absolute.Complete (model ν l k p (twist m)) ρ),
      (∀ v, π (f.map v) = v) ∧
      (∀ x, π x = 0 ↔ x ∈ torsionPart _ τ σ) ∧
      ∀ x y, Split.first u x y = d.B.val (π x) (π y)

def CurveData {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool)
    (l k : ℤ) (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1))
    (ρ : CasselsRelations.Arith.Places) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∃ _he : (model ν l k p (twist m)).IsElliptic, CurveMatrix τ σ ν l k p m (D m p) ρ

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} {D : Data (n+1)}
    (ρ : CasselsRelations.Arith.Places)

set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000

theorem curve_iff (z : Scope P Q l k h) (old : Place.Old Q l k)
    (S : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (R : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m)
    (G : FullSample τ σ ν l k P Q (n+1) h) :
    CurveData τ σ ν l k P Q h D ρ ↔ TangentData τ σ ν l k P Q h D := by
  rw [←pure_iff z old S R G]
  constructor
  · intro r m p i
    obtain ⟨he,a,f,π,u,e,t,b⟩ := r m p i
    have s := S _ i.1 _ i.2.1
    have w := Split.actual_entries u z old i.2.1 i.1 s a f (R _ i.1 _ i.2.1)
    exact ⟨he,a,f,π,e,t,fun x y =>
      (Split.read_full u s (G m p i).1 w x y).symm.trans (b x y)⟩
  intro r m p i
  obtain ⟨he,a,f,π,e,t,b⟩ := r m p i
  have s := S _ i.1 _ i.2.1
  let u := Split.actual s ν ρ
  have w := Split.actual_entries u z old i.2.1 i.1 s a f (R _ i.1 _ i.2.1)
  exact ⟨he,a,f,π,u,e,t,fun x y =>
    (Split.read_full u s (G m p i).1 w x y).trans (b x y)⟩

#print axioms CurveMatrix
#print axioms curve_iff
end FourSelmer.Pick
