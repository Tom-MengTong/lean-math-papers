module

public import CasselsArithmetic.FormulaValues

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Formula
open Delta FourLift
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
  {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "U" => UnitsCoeff K
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

theorem point_two (u v : V) : (2:ℕ) • weil u v = 0 := by
  have e : u+u=0 := Subtype.ext
    ((two_nsmul _).symm.trans (AddSubgroup.torsionBy.nsmul_iff.mp u.property))
  rw [two_nsmul,← weil_add,e,weil,map_zero,AddMonoidHom.zero_apply,map_zero]

theorem shift (x y : Z) (p : Lift x) (f : Raised x) (z γ : Z2 G U)
    (e : ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h))
    (l : Lift x) (i : corrected f y 0 (FourLift.identity X) l γ) :
    unitsRepH2Equiv K (H2pi _ _ γ) - unitsRepH2Equiv K (H2pi _ _ z) = term y l p := by
  obtain ⟨t,w,g⟩ := cup (diff l p) y
  have d : γ-z = t := by
    apply Subtype.ext
    funext ⟨s,u⟩
    change γ.val (s,u) - z.val (s,u) = t.val (s,u)
    rw [i.2,e,g,Pi.zero_apply,sub_zero,← map_smul,Mark.weil_eq,← weil_sub,residual_sub]
  rw [← map_sub,← map_sub (H2pi G U),d,w]
  rfl

omit [CharZero K] in
theorem br_two (z : Z2 G U) (e : ∀ g h, (2:ℕ) • z.val (g,h) = 0) :
    (2:ℕ) • unitsRepH2Equiv K (H2pi _ _ z) = 0 := by
  have p : (2:ℕ) • z = 0 := by
    apply Subtype.ext
    funext ⟨g,h⟩
    exact e g h
  rw [← map_nsmul,← map_nsmul,p,map_zero,map_zero]

end Formula
end
end CasselsRelations.Arith
