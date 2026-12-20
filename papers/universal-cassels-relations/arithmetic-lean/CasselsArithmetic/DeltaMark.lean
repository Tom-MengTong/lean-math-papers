module

public import CasselsArithmetic.FourFormula
public import CasselsArithmetic.PlaneWeil
public import CasselsArithmetic.SymmetricWeil
public import CasselsArithmetic.CommonKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K

def up (X : WeierstrassCurve K) : X.TorsionCoeff 2 →+ X.TorsionCoeff 4 where
  toFun z := ⟨z.val,by
    rw [AddSubgroup.torsionBy.nsmul_iff,show (4:ℕ) = 2*2 by rfl,mul_smul,
      AddSubgroup.torsionBy.nsmul_iff.mp z.property,smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inj (X : WeierstrassCurve K) : Function.Injective (up X) :=
  fun _ _ e => Subtype.ext (congrArg (fun P : X.TorsionCoeff 4 => P.val) e)

def cut (p : X.TorsionCoeff 4) (e : (2:ℕ) • p = 0) : X.TorsionCoeff 2 :=
  ⟨p.val,AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← AddSubgroup.coe_nsmul,e];rfl)⟩

theorem cut_up (p : X.TorsionCoeff 4) (e : (2:ℕ) • p = 0) :
    up X (cut p e) = p := rfl

structure Mark (X Y : WeierstrassCurve K) where
  f : X.TorsionCoeff 4 ≃+ Y.TorsionCoeff 4
  act : ∀ (g : G) x, f (g • x) = g • f x

variable (m : Mark X Y)

def Mark.two : X.TorsionCoeff 2 →+[G] Y.TorsionCoeff 2 where
  toFun z := cut (m.f (up X z)) (by
    have h : (2:ℕ) • z = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp z.property)
    rw [← map_nsmul,← map_nsmul,h,map_zero,map_zero])
  map_zero' := inj Y (by rw [cut_up,map_zero,map_zero,map_zero])
  map_add' x y := inj Y (by rw [cut_up,map_add (up Y),cut_up,cut_up,map_add,map_add])
  map_smul' g z := inj Y (m.act g (up X z))

theorem Mark.on_two (z : X.TorsionCoeff 2) : up Y (m.two z) = m.f (up X z) := rfl

theorem Mark.injective : Function.Injective m.two :=
  fun _ _ e => inj X (m.f.injective (congrArg (up Y) e))

variable [CharZero K] [X.IsElliptic] [Y.IsElliptic]
def weil (x y : X.TorsionCoeff 2) : U :=
  kummerCoeffInclHom K 2 (X.torsionCoeffWeilPairing 2 (two_unit K) x y)

theorem Mark.weil_eq (x y : X.TorsionCoeff 2) :
    weil (m.two x) (m.two y) = weil x y :=
  congrArg (kummerCoeffInclHom K 2) (Plane.weil m.two m.injective x y)

theorem weil_sub (x y z : X.TorsionCoeff 2) :
    weil (x-y) z = weil x z - weil y z := by
  simp only [weil,map_sub,AddMonoidHom.sub_apply]

theorem weil_add (x y z : X.TorsionCoeff 2) :
    weil (x+y) z = weil x z + weil y z := by
  simp only [weil,map_add,AddMonoidHom.add_apply]

end Delta
end
end CasselsRelations.Arith
