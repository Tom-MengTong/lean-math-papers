module

public import CasselsArithmetic.AbsolutePair
public import CasselsArithmetic.AbsoluteZero

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LiftFour
open Delta FourLift Absolute
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {τ : Places}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "W" => Z1 G M
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "S₄" => X.selmerGroup (L := Loc) τ 4
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- Multiplication by two, with codomain restricted to two-torsion. -/
def reduce (X : WeierstrassCurve ℚ) : X.TorsionCoeff 4 →+[G] X.TorsionCoeff 2 where
  toFun z := cut ((2 : ℕ) • z) (by
    rw [← mul_smul]
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp z.property))
  map_zero' := inj X (by rw [cut_up,smul_zero,map_zero])
  map_add' x y := inj X (by rw [cut_up,map_add (up X),cut_up,cut_up,smul_add])
  map_smul' g z := inj X (show (2:ℕ) • (g • z) = g • ((2:ℕ) • z) by
    rw [two_nsmul,two_nsmul,smul_add])

def down : H1 G M →+ H1 G V :=
  explicitCoeff1 G M (reduce X) continuous_of_discreteTopology

def rep (a : W) : Z :=
  cocyclesMap1 G M G V (ContinuousMonoidHom.id G) (reduce X)
    continuous_of_discreteTopology (fun g m => (reduce X).map_smul g m) a

omit [X.IsElliptic] in
theorem projected (a : W) : down (H1pi _ _ a) = H1pi _ _ (rep a) := by
  rw [down,QuotientAddGroup.mk'_apply,explicitCoeff1_mk]
  rfl

def via (a : W) : Lift (rep a) := ⟨a, fun g => by
  unfold rep
  erw [cocyclesMap1_apply]
  rfl⟩

omit [X.IsElliptic] in
theorem of_lift {x : Z} (f : Lift x) : down (H1pi _ _ f.a) = H1pi _ _ x := by
  rw [projected]
  congr 1
  apply Subtype.ext
  funext g
  exact inj X (((via f.a).twice g).symm.trans (f.twice g))

end LiftFour
end
end CasselsRelations.Arith
