module

public import CasselsArithmetic.StatementProjection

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
local notation "π" => WeierstrassCurve.selmerShaMap (Xcurve (b i) D) (L := Loc) τ 2
local notation "Q" => AddSubgroup.torsionBy (WeierstrassCurve.shafarevichTateGroup (Xcurve (b i) D)
  (L := Loc) τ) (2:ℕ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

/-- A single summand, expressed through the curve's own Tate-Shafarevich
group. The two classes can be evaluated with any admissible lifts. -/
theorem cochain (x y : V t) (v : AddCircle (1:ℚ)) :
    let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
    DescentTwo.ByLifts (X := Xcurve (b i) D) τ (projectSha t i x) (projectSha t i y) v ↔
      toQZ (Φ t (Pi.single i 1) x y) = v := by
  have e := Atlas.onto t
  obtain ⟨a,ha⟩ := e (forget t x)
  obtain ⟨b',hb⟩ := e (forget t y)
  have ax : (forget t).symm (Atlas.project t a) = x :=
    (forget t).symm_apply_eq.mpr ha
  have by' : (forget t).symm (Atlas.project t b') = y :=
    (forget t).symm_apply_eq.mpr hb
  rw [← ax,← by',projection,projection]
  exact DescentTwo.characterization t i a b' v

/-- The linear map is precisely the sum of the individually evaluated forms. -/
theorem sum (u : U) (x y : V t) :
    Φ t u x y = ∑ i : Trace.Pick u, Φ t (Pi.single i.val 1) x y :=
  Intrinsic.sum t u (forget t x) (forget t y)

end Statement
end
end CasselsRelations.Arith
