module

public import CasselsArithmetic.MainResultEntries

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open LinearMap
variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommMonoid V] [Module F V]
    (J : Submodule F U) (C : (U ⧸ J) →ₗ[F] V)
    {m : ℕ}
set_option maxHeartbeats 180000

/-- Compose with the projection once, at the level of linear maps. -/
def via : U →ₗ[F] V := C.comp J.mkQ

theorem via_apply (u : U) : via J C u = C (J.mkQ u) := rfl

theorem via_kills : J ≤ ker (via J C) := by
  intro u hu
  rw [mem_ker,via_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hu,map_zero]

theorem via_extend {V : Type} [AddCommGroup V] [Module F V] (K : Submodule F U) (e : J ≤ K)
    (W : ((K : Submodule F U) ⧸ J.comap K.subtype) →ₗ[F] V) :
    ∃ Y : U →ₗ[F] V, J ≤ ker Y ∧ ∀ u : K, Y u.val = via (J.comap K.subtype) W u :=
  extended J K e W

end MainResult
end
end CasselsRelations.Arith
