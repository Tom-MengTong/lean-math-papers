module

public import CasselsArithmetic.OutcomeRow
public import CasselsArithmetic.StatementForm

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

omit [Fintype I] in
theorem exact_on_selmer :
    let _ : (X).IsElliptic := (t.good i).elliptic.2
    (Absolute.pairing (t.complete i)).ker = (LiftFour.project X τ).range := by
  let _ : (X).IsElliptic := (t.good i).elliptic.2
  exact LiftFour.equality (t.complete i) (local_global (t.good i) (t.cert i) t.adm (t.cv i) τ)

/-- Project a Selmer lift and pass to the marked pure space. -/
def fromFour : S₄ →+ V t := by
  let _ : (X).IsElliptic := (t.good i).elliptic.2
  exact (forget t).symm.toAddMonoidHom.comp ((Atlas.project t).comp
    ((move t i).symm.toAddMonoidHom.comp (LiftFour.project X τ)))

def coord : S →+ V t :=
  (forget t).symm.toAddMonoidHom.comp (Atlas.project t)

theorem at_coord (x y : S) :
    Φ t (Pi.single i 1) (coord t x) (coord t y) = native t i x y := by
  change Φ t _ ((forget t).symm (Atlas.project t x)) ((forget t).symm (Atlas.project t y)) = _
  rw [Statement.apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,Atlas.pull,atPair_unit]

end Outcome
end
end CasselsRelations.Arith
