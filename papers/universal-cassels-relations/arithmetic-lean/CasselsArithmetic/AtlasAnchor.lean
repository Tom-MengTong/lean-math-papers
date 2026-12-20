module

public import CasselsArithmetic.AtlasSections
public import CasselsArithmetic.AtlasTable
public import CasselsArithmetic.FormulaCompare
public import CasselsArithmetic.BlockAnchored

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

omit [Fintype I] in
/-- The entry computed on each curve is characterized by the usual
zero-correction cochain formula, summing all local invariants. -/
theorem characterized (i : I) (x y : S) (v : AddCircle (1:ℚ)) :
    let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
    Formula.Rule τ (move t i x) (move t i y) v ↔ ZMod.toRatAddCircle 2 (native t i x y) = v := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  constructor
  · intro e
    exact Absolute.read (t.complete i) (Formula.corrected τ (t.complete i) e)
  intro eq
  rw [← eq]
  exact Formula.to_rule τ (Absolute.spec (t.complete i) _ _)

variable {n r : ℕ} {L : Tail n P} {f : Site n P → ℕ}
    [(Xcurve (b t.ref) D).IsElliptic]
    [(model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).IsElliptic]
    (z : Chart (b t.ref) D τ L f (t.good t.ref))
    {a : Vec r →ₗ[F] Vec n}
    {y : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ z.ψ.dual.degree}

/-- This pins down the reference block on the same sections used for
the three comparisons. -/
theorem anchor (y : Vec r →+ (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ z.ψ.dual.degree) :
    z.agrees (table t (baseK z) (baseH z y) (Trace.rows o b t.ref).ref).1 := by
  intro j i v p
  rw [top]
  change ZMod.toRatAddCircle 2 (atPair t _ _ (Pi.single t.ref 1)) = v
  rw [atPair_unit,native,reference,reference,baseK,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,toOrdinary_apply,toOrdinary_apply]
  exact Formula.old τ (t.complete t.ref) (Delta.reindex_value τ z.degree p)

end Atlas
end
end CasselsRelations.Arith
