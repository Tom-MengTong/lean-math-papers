module

public import CasselsArithmetic.ScalarFormSource
public import CasselsArithmetic.AtlasAnchor
public import CasselsArithmetic.SignedEquality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement Domain
variable [(Xcurve (b t.ref) D).IsElliptic]
    [(model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).IsElliptic]
    (φ : Isogeny (model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).toAffine
      (Xcurve (b t.ref) D).toAffine) (d : φ.degree = 2)
local notation "T" => φ.dual.selmerGroup (L := Loc) τ

variable (x y : φ.dual.selmerGroup (L := Loc) τ)

/-- Restriction on the entire signed group. The signed isogeny formula
uses the opposite direction to the common form on the primary classes. -/
theorem restriction :
    Φ t (Pi.single t.ref 1) (source t φ d x) (source t φ d y) =
      Signed.form φ τ d x y := by
  apply ZMod.toRatAddCircle_injective 2
  have e := φ.degree_dual.trans d
  change ZMod.toRatAddCircle 2 (Atlas.phi t (Pi.single t.ref 1)
    (Atlas.project t (toOrdinary τ e (φ.dual.selmerGroupToTorsion (L := Loc) τ x)))
    (Atlas.project t (toOrdinary τ e (φ.dual.selmerGroupToTorsion (L := Loc) τ y)))) = _
  rw [pull,atPair_unit,native,Atlas.reference,Atlas.reference,toOrdinary_apply,toOrdinary_apply]
  exact Formula.old τ (t.complete t.ref) (Delta.reindex_value τ e (Signed.four φ τ d x y))

end ScalarForm
end
end CasselsRelations.Arith
