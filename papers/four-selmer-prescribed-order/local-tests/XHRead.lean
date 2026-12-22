import XHRows

/-! Recognition of canonical matrices read from full two-Selmer.
No norm grid or factorization of a matrix entry is an input to FullRead. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def FullRead {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (p : ℕ) (m : List ℕ) (d : Frame (n+1))
    [(model ν l k p (twist m)).IsElliptic] : Prop :=
  Aligned (width l k p) p (affineValue l k p) m d ∧
  ∃ f : Atlas τ σ ν l k p m d,
    ∀ x y, d.B.val x y = fullValue ν l k p (twist m) (f.map x) (f.map y)

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} [(model ν l k p (twist m)).IsElliptic]
    (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
    (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
include z hm s

theorem Atlas.full_value (a : Aligned (width l k p) p (affineValue l k p) m d)
    (f : Atlas τ σ ν l k p m d) (x y : Space d.a d.b) :
    let A := addresses (width l k p) (affineValue l k p) m d
    fullValue ν l k p (twist m) (f.map x) (f.map y) =
      tangentValue (Urow ν l p m) (Vrow ν l k p m) (A x) (A y) := by
  intro A
  let e := Atlas.classes z.pool hm s a f
  refine ((cosetRep.self (e x)).read s (cosetRep.self (e y))).trans ?_
  unfold pairingAt e
  rw [Atlas.names,Atlas.names]
  rfl

include old hp R
theorem fullRead_iff :
    FullRead τ σ ν l k p m d ↔ TangentRow τ σ ν l k p m d := by
  constructor
  · rintro ⟨a,f,g⟩
    obtain ⟨t,u⟩ := LinkedRow.presentation z old hp hm s R ν
    have i : TangentRow τ σ ν l k p m t := u τ σ
    obtain ⟨B,rfl⟩ := Aligned.layout a
    obtain ⟨C,rfl⟩ := Aligned.layout i.layout
    have eq : B = C := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (g x y).trans ((Atlas.full_value z hm s a f x y).trans
        (TangentRow.evaluate z old hp hm s R i x y).symm)
    exact eq.symm ▸ i
  intro g
  obtain ⟨f⟩ := g.atlas
  exact ⟨g.layout,f,fun x y => (TangentRow.evaluate z old hp hm s R g x y).trans
    (Atlas.full_value z hm s g.layout f x y).symm⟩

#print axioms Atlas.full_value
#print axioms fullRead_iff
end FourSelmer.Pick
