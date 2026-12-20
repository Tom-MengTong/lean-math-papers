module

public import CasselsArithmetic.CoordinateExact

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Coordinate
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas GlobalTag

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

open Flexible
variable (s : Split D q l)
local notation "G" => t.good t.ref

variable {n r : ℕ} {L : Tail n P} {f j : Site n P → ℕ}
  (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  {a : Vec r →ₗ[F] Vec n}
  (d : Split D f j)
local notation "pK" => AddMonoidHom.comp (Atlas.project t) A
local notation "pH" => AddMonoidHom.comp (Atlas.project t) B

omit [Fintype I]

/-- Unevaluated exactness of the basis in the statement of the
prescription theorem, for the actual normalized squareclass projection.
The two full spaces are the two spaces cut out by the local tests. -/
theorem adapted (e : Adapted t A B) :
    ∃ (L : Tail n P) (f j : Site n P → ℕ) (d : Split D f j) (a : Vec r →ₗ[F] Vec n),
      Aligned o L f D ∧ Function.Injective a ∧
      (∀ w : Column n P,
       (passes D f w 0 0 ↔ ∃ v : Vec n, w = embed L (v,0)) ∧
       (passes D f w (dot (eps ∘ f) w) 1 ↔ ∃ k : Vec n, w = embed L (0,k))) ∧
      Function.Injective (pK) ∧ Function.Exact (pK) (alpha t d) ∧
      (alpha t d).range = (colH L a).range ∧
      (∀ y, alpha t d (pH y) = embed L (a y,0)) ∧
      ∃ R₀ : Alt n, Plane.Common o L f D τ R₀ ∧ LinearMap.ker R₀.val = LinearMap.range a := by
  obtain ⟨full,L,f,a,al,i,k,v,rad⟩ := e
  obtain ⟨j,s⟩ := split_aligned al
  obtain ⟨inj,eq,im⟩ := sequence t A B s full k v i
  exact ⟨L,f,j,s,a,al,i,split_spaces al,inj,eq,im,right_read t B s v,rad⟩

end Coordinate
end
end CasselsRelations.Arith
