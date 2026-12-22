import XHCoord

/-! The local products give an actual alternating bilinear form on
the whole cohomological two-Selmer group of a covered curve, killing
rational two-torsion. No duality or four-descent theorem is used. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def HasFullForm (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p d : ℕ)
    [(model ν l k p d).IsElliptic] : Prop :=
  ∃ B : forms F (Two (model ν l k p d) τ σ),
    (∀ x y, B.val x y = fullValue ν l k p d x y) ∧
    ∀ x ∈ torsionPart (model ν l k p d) τ σ, B.val x = 0

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} [(model ν l k p (twist m)).IsElliptic]
    (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
    (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
    (C : Covered τ σ ν l k p (twist m))
include z old hp hm s R C

theorem Atlas.full_projection (g : TangentRow τ σ ν l k p m d)
    (f : Atlas τ σ ν l k p m d) :
    ∃ π : Two (model ν l k p (twist m)) τ σ →ₗ[F] Space d.a d.b,
      (∀ v, π (f.map v) = v) ∧
      (∀ x, π x = 0 ↔ x ∈ torsionPart _ τ σ) ∧
      ∀ x y, fullValue ν l k p (twist m) x y = d.B.val (π x) (π y) := by
  obtain ⟨π,rep,right,ker⟩ := Atlas.projection z.pool hm s g.layout f C
  refine ⟨π,right,ker,fun x y => ?_⟩
  let e := Atlas.classes z.pool hm s g.layout f
  have a : cosetRep x (e (π x)) := rep x
  have b : cosetRep y (e (π y)) := rep y
  exact (a.read s b).trans (Atlas.isometry z old hp hm s R g f _ _)

theorem Covered.full_form : HasFullForm τ σ ν l k p (twist m) := by
  obtain ⟨d,G⟩ := LinkedRow.presentation z old hp hm s R ν
  have g : TangentRow τ σ ν l k p m d := G τ σ
  obtain ⟨f⟩ := g.atlas
  obtain ⟨π,_,ker,b⟩ := Atlas.full_projection z old hp hm s R C g f
  refine ⟨⟨LinearMap.BilinForm.comp d.B.val π π,fun x => d.B.property (π x)⟩,
    fun x y => (b x y).symm,?_⟩
  intro x hx
  apply LinearMap.ext
  intro y
  change d.B.val (π x) (π y) = 0
  rw [(ker x).mpr hx,map_zero,LinearMap.zero_apply]

#print axioms Atlas.full_projection
#print axioms Covered.full_form
end FourSelmer.Pick
