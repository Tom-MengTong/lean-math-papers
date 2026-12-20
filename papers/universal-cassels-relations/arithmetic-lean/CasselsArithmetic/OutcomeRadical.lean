module

public import CasselsArithmetic.OutcomeExact

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Outcome
open Primes CasselsRelations.Frame
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
  {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 110000

open Atlas Statement
variable (t : Data o b D g τ) (i : I)
local notation "X" => Xcurve (b i) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "S₄" => WeierstrassCurve.selmerGroup (Xcurve (b i) D) (L := Loc) τ 4

theorem radical_iff (x : S) :
    let _ : (X).IsElliptic := (t.good i).elliptic.2
    Φ t (Pi.single i 1) (coord t x) = 0 ↔
      move t i x ∈ (LiftFour.project X τ).range := by
  let _ : (X).IsElliptic := (t.good i).elliptic.2
  dsimp only
  rw [← exact_on_selmer t i,AddMonoidHom.mem_ker]
  constructor
  · intro k
    apply AddMonoidHom.ext
    intro y
    obtain ⟨z,rfl⟩ := (move t i).surjective y
    change native t i x z = 0
    rw [← at_coord t i,k,LinearMap.zero_apply]
  · intro k
    apply LinearMap.ext
    intro y
    obtain ⟨z,hz⟩ := Atlas.onto t (forget t y)
    have u : y = coord t z := by
      change y = (forget t).symm (Atlas.project t z)
      rw [hz,AddEquiv.symm_apply_apply]
    rw [u,at_coord,LinearMap.zero_apply]
    exact DFunLike.congr_fun k (move t i z)

/-- The radical of a single form on the common pure space is exactly
the image of that curve's four-Selmer group in the same coordinates. -/
theorem radical :
    (LinearMap.ker (Φ t (Pi.single i 1))).toAddSubgroup = (fromFour t i).range := by
  let _ : (X).IsElliptic := (t.good i).elliptic.2
  ext x
  change Φ t (Pi.single i 1) x = 0 ↔ ∃ a, fromFour t i a = x
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Atlas.onto t (forget t x)
    have u : x = coord t z := by
      change x = (forget t).symm (Atlas.project t z)
      rw [hz,AddEquiv.symm_apply_apply]
    rw [u] at h ⊢
    obtain ⟨a,ha⟩ := (radical_iff t i z).mp h
    refine ⟨a,?_⟩
    change coord t ((move t i).symm (LiftFour.project X τ a)) = _
    rw [ha,AddEquiv.symm_apply_apply]
  · rintro ⟨a,rfl⟩
    exact (radical_iff t i ((move t i).symm (LiftFour.project X τ a))).mpr
      ⟨a,((move t i).apply_symm_apply _).symm⟩

end Outcome
end
end CasselsRelations.Arith
