import NHCup

/-! On every retained row the actual pullback has precisely the
four-to-two radical. The projection to matrix coordinates kills exactly
the image of the rational two-torsion. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction CasselsRelations.Arith
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
local instance (v : CasselsRelations.Arith.Place) : Algebra ℚ (Loc v) := DivisionRing.toRatAlgebra
namespace FourSelmer.Completions
open FourSelmer.Pick

def cupChoice : CasselsRelations.Arith.Places := fun _ => IsSepClosed.lift

def Reads {n : ℕ} (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (u : ∀ ρ : CasselsRelations.Arith.Places, Absolute.Complete W ρ) (d : Frame (n+1)) : Prop :=
  ∃ proj : Tower.S W 2 →+ Space d.a d.b, Function.Surjective proj ∧ proj.ker = torsion W ∧
    (∀ ρ x y, cup (u ρ) x y = d.B.val (proj x) (proj y)) ∧
    ∀ x, lifts W x ↔ ∀ v, d.B.val (proj x) v = 0

variable {n p : ℕ} {m : List ℕ} {l k : ℤ} {ν : Bool}
  {τ : QFinPlaces} {σ : QRealPlace}
  {d : Frame (n+1)}
local notation "W" => Pick.model ν l k p (twist m)
variable [(Pick.model ν l k p (twist m)).IsElliptic]

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

/-- A marked projection is determined by its divisor labels and its kernel. -/
theorem projection_unique (s : RowSize l k p (twist m))
    (f g : Atlas τ σ ν l k p m d)
    (proj proj' : Two W τ σ →ₗ[F] Space d.a d.b)
    (a : ∀ v, proj (f.map v) = v) (b : ∀ x, proj x = 0 ↔ x ∈ torsionPart W τ σ)
    (a' : ∀ v, proj' (g.map v) = v) (b' : ∀ x, proj' x = 0 ↔ x ∈ torsionPart W τ σ) :
    proj = proj' := by
  obtain ⟨hd,hp,hM⟩ := s.shifts ν
  have e := Family.separated hd hp hM (s.sum ν)
  have eq (v) : f.map v = g.map v := ProductClass.unique (f.named v) (g.named v) e
  apply LinearMap.ext
  intro x
  have t : x - f.map (proj x) ∈ torsionPart W τ σ :=
    (b _).mp (by rw [map_sub,a,sub_self])
  have h := (b' _).mpr t
  rw [map_sub, eq, a', sub_eq_zero] at h
  exact h.symm

/-- The local embeddings can vary *after* choosing the projection. -/
theorem reads (s : RowSize l k p (twist m))
    (H : ∀ ρ, CurveMatrix τ σ ν l k p m d ρ) :
    Reads W (Split.actual s ν) d := by
  obtain ⟨_,f,proj,u,a,b,_⟩ := H cupChoice
  let e := common W τ σ 2
  let g := proj.toAddMonoidHom.comp e.toAddMonoidHom
  have onto : Function.Surjective g := by
    intro v
    exact ⟨e.symm (f.map v),a v⟩
  have entry (ρ : CasselsRelations.Arith.Places) (x y : Tower.S W 2) :
      cup (Split.actual s ν ρ) x y = d.B.val (g x) (g y) := by
    obtain ⟨_,f',proj',u',a',b',c'⟩ := H ρ
    have h := projection_unique s f f' proj proj' a b a' b'
    subst proj'
    exact c' (e x) (e y)
  refine ⟨g,onto,?_,entry,?_⟩
  · ext x
    rw [AddMonoidHom.mem_ker,torsion_iff W τ σ]
    exact b (e x)
  intro x
  rw [radical u (Split.patch s cupChoice)]
  constructor
  · intro h v
    obtain ⟨y,rfl⟩ := onto v
    exact (entry cupChoice x y).symm.trans (h y)
  exact fun h y => (entry cupChoice x y).trans (h (g y))

theorem Reads.independent {X : WeierstrassCurve ℚ} [X.IsElliptic]
    {u : ∀ ρ : CasselsRelations.Arith.Places, Absolute.Complete X ρ}
    (H : Reads X u d) (i j : CasselsRelations.Arith.Places) (x y : Tower.S X 2) :
    cup (u i) x y = cup (u j) x y := by
  obtain ⟨_,_,_,e,_⟩ := H
  exact (e i x y).trans (e j x y).symm

#print axioms projection_unique
#print axioms reads
#print axioms Reads.independent
end FourSelmer.Completions
