module

public import CasselsArithmetic.DescentTwoClass
public import CasselsArithmetic.IntrinsicFirst

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace DescentTwo
open Primes CasselsRelations.Frame Blocks42 Atlas
variable {I P : Type} [Fintype I] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P}
    {g : Closure} {τ : Places} (t : Data o b D g τ)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- An individual pairing on the pure group is exactly the pullback
of the alternating form on Sha[2] defined by the cochain formula.
The two Sha groups for different rows need not be identified. -/
theorem first (i : I) (x y : S) :
    let X := Xcurve (b i) D
    let _ : X.IsElliptic := (t.good i).elliptic.2
    let π := X.selmerShaMap (L := Loc) τ 2
    Intrinsic.first t i (Atlas.project t x) (Atlas.project t y) =
      form (t.complete i) rfl rfl (π (move t i x)) (π (move t i y)) := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  dsimp only
  exact (Intrinsic.lift t i x y).trans
    (from_selmer (t.complete i) rfl rfl (move t i x) (move t i y)).symm

/-- The graph of each entry on the pure quotient, now with *any*
correction and any Selmer lifts of the corresponding Sha classes. -/
theorem characterization (i : I) (x y : S) (v : AddCircle (1:ℚ)) :
    let X := Xcurve (b i) D
    let _ : X.IsElliptic := (t.good i).elliptic.2
    let π := X.selmerShaMap (L := Loc) τ 2
    ByLifts (X := X) τ (π (move t i x)) (π (move t i y)) v ↔
      toQZ (Intrinsic.first t i (Atlas.project t x) (Atlas.project t y)) = v := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  dsimp only
  rw [first]
  exact iff_eval (t.complete i) rfl rfl _ _ _

end DescentTwo
end
end CasselsRelations.Arith
