module

public import CasselsArithmetic.AtlasValue

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

variable {n r : ℕ}
  (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)

/-- Three blocks of the actual binary pairing sum. All three use the same
left and right sections and the same choice of reference. -/
def table : (I → F) →ₗ[F] Blocks n r :=
  LinearMap.prod
    (LinearMap.pi fun x : Slot n => atPair t
      (A (unitVec (x.2.castLT (x.2.isLt.trans x.1.isLt)))) (A (unitVec x.1)))
    (LinearMap.prod
      (LinearMap.pi fun x : Fin n × Fin r => atPair t (A (unitVec x.1)) (B (unitVec x.2)))
      (LinearMap.pi fun x : Slot r => atPair t
        (B (unitVec (x.2.castLT (x.2.isLt.trans x.1.isLt)))) (B (unitVec x.1))))

theorem top (u : U) (j : Fin n) (i : Fin j.val) :
    (table t A B u).1 ⟨j,i⟩ = atPair t
      (A (unitVec (i.castLT (i.isLt.trans j.isLt)))) (A (unitVec j)) u := rfl

theorem across (u : U) (i : Fin n) (j : Fin r) :
    (table t A B u).2.1 (i,j) = atPair t (A (unitVec i)) (B (unitVec j)) u := rfl

theorem bottom (u : U) (j : Fin r) (i : Fin j.val) :
    (table t A B u).2.2 ⟨j,i⟩ = atPair t
      (B (unitVec (i.castLT (i.isLt.trans j.isLt)))) (B (unitVec j)) u := rfl

end Atlas
end
end CasselsRelations.Arith
