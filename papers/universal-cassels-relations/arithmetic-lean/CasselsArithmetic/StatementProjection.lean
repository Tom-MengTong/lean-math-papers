module

public import CasselsArithmetic.StatementForm
public import CasselsArithmetic.DescentTwoNative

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

local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
variable (i : I)
local notation "X" => Xcurve (b i) D
local notation "π" => WeierstrassCurve.selmerShaMap (Xcurve (b i) D) (L := Loc) τ 2
local notation "Q" => AddSubgroup.torsionBy (WeierstrassCurve.shafarevichTateGroup (Xcurve (b i) D)
  (L := Loc) τ) (2:ℕ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

omit [Fintype I]
theorem point :
    π (Atlas.torsion (t.good i) τ) = 0 := by
  let _ : (X).IsElliptic := (t.good i).elliptic.2
  have p : (Atlas.torsion (t.good i) τ).val ∈ ((X).kummerMap 2 (two_unit ℚ)).range :=
    ⟨rationalT _ _,rfl⟩
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker] at p
  apply Subtype.ext
  apply Subtype.ext
  exact ((X).coe_selmerShaMap (L := Loc) τ 2 (Atlas.torsion (t.good i) τ)).trans p

/-- Each curve has its own quotient of the common pure space. -/
def projectSha : V t →+ Q :=
  let f := (π).comp (move t i).toAddMonoidHom
  let q : Pure t →+ Q := QuotientAddGroup.lift (Atlas.line (t.good t.ref) τ) f (by
    intro x hx
    change x = 0 ∨ x = Atlas.torsion (t.good t.ref) τ at hx
    rw [AddMonoidHom.mem_ker]
    rcases hx with rfl|rfl
    · exact map_zero f
    change π (move t i _) = _
    rw [mark t i,point t i])
  q.comp (forget t).toAddMonoidHom

theorem projection (x : S) :
    projectSha t i ((forget t).symm (Atlas.project t x)) = π (move t i x) := rfl

theorem surjective : Function.Surjective (projectSha t i) := by
  let _ : (X).IsElliptic := (t.good i).elliptic.2
  intro x
  obtain ⟨y,rfl⟩ := (X).selmerShaMap_surjective (L := Loc) τ (two_unit ℚ) x
  obtain ⟨z,rfl⟩ := (move t i).surjective y
  exact ⟨_,projection t i z⟩

end Statement
end
end CasselsRelations.Arith
