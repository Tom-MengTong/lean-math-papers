module

public import CasselsArithmetic.DeltaCancel
public import CasselsArithmetic.DeltaKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

variable [CharZero K] [X.IsElliptic]
def forget (x : C) (g : G) := (x.val g).val

theorem from_zero (x y : C) (f : G → X.PointCoeff)
    (e : MS.ZeroCorrection X (forget x) (forget y) f) (m : Mark X X) :
    ∃ a : Raised x, (∀ g, (a.f g).val = f g) ∧ corrects a y 0 m := by
  let a : Raised x := ⟨fun g => ⟨f g, AddSubgroup.torsionBy.nsmul_iff.mpr (e.four g)⟩,
    e.cont.subtype_mk _,fun g => Subtype.ext (e.lift g)⟩
  refine ⟨a,fun _ => rfl,continuous_const,fun g h k => ?_⟩
  rw [← map_smul m.two,m.weil_eq]
  simp only [Pi.zero_apply,smul_zero,sub_zero,add_zero]
  obtain ⟨_,_,t⟩ := e.cup g h k
  exact t.symm

theorem from_local (x y : C) (f : Raised x) (m : Mark X X) (i : ∀ z, m.f z = z)
    (P : X.PointCoeff) (γ : Z2 G U)
    (e : MS.LocalFour X (forget x) (forget y) (fun g => (f.f g).val) P γ) :
    ∃ a : Lift x, corrected f y 0 m a γ := by
  obtain ⟨a,u⟩ := lift_at (x := x) m P (by
    intro g
    change _ = (m.f (up X (x.val g))).val
    rw [i]
    exact e.lift g)
  refine ⟨a,⟨P,u⟩,fun g h => ?_⟩
  rw [Pi.zero_apply,sub_zero,← map_smul m.two,m.weil_eq]
  have t := e.cup g h
  have j := u g
  rw [i] at j
  rw [← j] at t
  obtain ⟨_,_,t⟩ := t
  exact t

end Delta
end
end CasselsRelations.Arith
