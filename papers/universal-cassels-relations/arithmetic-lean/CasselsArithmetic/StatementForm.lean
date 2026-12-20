module

public import CasselsArithmetic.StatementSpace

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Blocks42 Atlas Module LinearMap
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 60000

variable (t : Data o b D g τ)
local notation "U" => I → F

/-- The matrix-free form on the entire pure space. -/
def pair (u : U) : V t →ₗ[F] V t →ₗ[F] F :=
  let b (x : V t) := (AddMonoidHom.mk' (fun y : V t =>
    Atlas.phi t u (forget t x) (forget t y))
    (by intro y z;rw [map_add,phi_right])).toZModLinearMap 2
  (AddMonoidHom.mk' b (by
    intro x y
    apply LinearMap.ext
    intro z
    change Atlas.phi t u (forget t (x+y)) (forget t z) = _ + _
    rw [map_add,phi_left]
    rfl)).toZModLinearMap 2

/-- The map Φ_D in Theorems 1.1 and 1.2. -/
def Φ : U →ₗ[F] V t →ₗ[F] V t →ₗ[F] F :=
  (AddMonoidHom.mk' (pair t) (by
    intro u v
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact map_add (atPair t ((onto t (forget t x)).choose)
      ((onto t (forget t y)).choose)) u v)).toZModLinearMap 2

theorem apply (u : U) (x y : V t) :
    Φ t u x y = Atlas.phi t u (forget t x) (forget t y) := rfl

theorem alternating (u : U) : LinearMap.IsAlt (Φ t u) :=
  fun x => phi_alt t u (forget t x)

theorem kernel (u : U) : u ∈ ker (Φ t) ↔ Rel t u := by
  rw [mem_ker]
  constructor
  · intro e x y
    exact LinearMap.congr_fun (LinearMap.congr_fun e ((forget t).symm x)) ((forget t).symm y)
  intro e
  exact LinearMap.ext fun x => LinearMap.ext fun y => e (forget t x) (forget t y)

end Statement
end
end CasselsRelations.Arith
