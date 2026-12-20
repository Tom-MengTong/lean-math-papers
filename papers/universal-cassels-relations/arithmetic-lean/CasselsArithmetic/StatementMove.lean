module

public import CasselsArithmetic.StatementForm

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

open Delta MarkedCup
variable (t' : Data o b D g τ) (i : I)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => Xcurve (b t'.ref) D
local notation "Z" => Xcurve (b i) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

omit [Fintype I] in
/-- The three transports of a marked Selmer class commute. -/
theorem compose (x : S) :
    move t' i (move t t'.ref x) = move t i x := by
  let _ : (X).IsElliptic := (t.good t.ref).elliptic.2
  let _ : (Y).IsElliptic := (t'.good t'.ref).elliptic.2
  let _ : (Z).IsElliptic := (t.good i).elliptic.2
  obtain ⟨z,e⟩ := QuotientAddGroup.mk'_surjective _ x.val
  have a := carry_class (t.good t.ref) (t.good t'.ref) t.root t.adm (t.cert t.ref)
    (t.cert t'.ref) (t.cv t.ref) (t.cv t'.ref) τ x e
  have d := carry_class (t'.good t'.ref) (t'.good i) t'.root t'.adm (t'.cert t'.ref)
    (t'.cert i) (t'.cv t'.ref) (t'.cv i) τ (move t t'.ref x) a
  have f := carry_class (t.good t.ref) (t.good i) t.root t.adm (t.cert t.ref)
    (t.cert i) (t.cv t.ref) (t.cv i) τ x e
  apply Subtype.ext
  refine d.symm.trans (Eq.trans ?_ f)
  congr 1
  apply Subtype.ext
  funext σ
  change (rows (t'.good t'.ref) (t'.good i) t'.root).two
    ((rows (t.good t.ref) (t.good t'.ref) t.root).two (z.val σ)) =
    (rows (t.good t.ref) (t.good i) t.root).two (z.val σ)
  apply Delta.inj _
  rw [Mark.on_two,Mark.on_two,Mark.on_two]
  simp only [rows,matchFour,Frame4.compare,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]

end Statement
end
end CasselsRelations.Arith
