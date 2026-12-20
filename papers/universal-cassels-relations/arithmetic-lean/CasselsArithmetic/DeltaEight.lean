module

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

def inc (X : WeierstrassCurve K) : X.TorsionCoeff 4 →+ X.TorsionCoeff 8 where
  toFun z := ⟨z.val,by
    rw [AddSubgroup.torsionBy.nsmul_iff,show (8:ℕ) = 2*4 by rfl,mul_smul,
      AddSubgroup.torsionBy.nsmul_iff.mp z.property,smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inc_inj (X : WeierstrassCurve K) : Function.Injective (inc X) :=
  fun _ _ e => Subtype.ext (congrArg (fun P : X.TorsionCoeff 8 => P.val) e)

/-- An additive choice of compatible coordinates. Equivariance is
required only modulo four. -/
structure Eight (m : Mark X Y) where
  A : X.TorsionCoeff 8 ≃+ Y.TorsionCoeff 8
  base : ∀ z, A (inc X z) = inc Y (m.f z)

variable {m : Mark X Y} {n : Mark X Z} (M : Eight m) (N : Eight n)

def Eight.action (M : Eight m) (g : G) : X.TorsionCoeff 8 →+ X.TorsionCoeff 8 where
  toFun z := M.A.symm (g • M.A z)
  map_zero' := by rw [map_zero,smul_zero,map_zero]
  map_add' _ _ := by rw [map_add,smul_add,map_add]

theorem Eight.old (g : G) (r : X.TorsionCoeff 4) :
    M.action g (inc X r) = inc X (g • r) := by
  change M.A.symm (g • M.A (inc X r)) = _
  apply M.A.injective
  rw [AddEquiv.apply_symm_apply,M.base,M.base,m.act]
  rfl

def gap (g : G) := N.action g - M.action g

theorem gap_old (g : G) (r : X.TorsionCoeff 4) : gap M N g (inc X r) = 0 := by
  rw [gap,AddMonoidHom.sub_apply, M.old,N.old,sub_self]

theorem gap_factors (g : G) {P Q : X.TorsionCoeff 8} (e : (4:ℕ) • P = (4:ℕ) • Q) :
    gap M N g P = gap M N g Q := by
  have k : (4:ℕ) • (P-Q) = 0 := by rw [smul_sub,e,sub_self]
  let r : X.TorsionCoeff 4 := ⟨(P-Q).val,AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← AddSubgroup.coe_nsmul,k];rfl)⟩
  rw [← sub_eq_zero,← map_sub]
  exact gap_old M N g r

theorem gap_two (g : G) (P : X.TorsionCoeff 8) :
    (2:ℕ) • gap M N g P = 0 := by
  have kill : (8:ℕ) • P = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
  rw [← map_nsmul, gap_factors M N g (Q := 0) (by rw [← mul_smul,smul_zero];exact kill),map_zero]

def bit (g : G) (P : X.TorsionCoeff 8) : X.TorsionCoeff 2 :=
  ⟨(gap M N g P).val,AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← AddSubgroup.coe_nsmul,gap_two];rfl)⟩

theorem read_bit (g : G) (P : X.TorsionCoeff 8) :
    inc X (up X (bit M N g P)) = gap M N g P := rfl

theorem unchanged_sign (g : G) (P : X.TorsionCoeff 8) :
    -(N.action g P) - -(M.action g P) = gap M N g P := by
  rw [show -N.action g P - -M.action g P = -(gap M N g P) by
    rw [gap,AddMonoidHom.sub_apply];abel]
  exact neg_eq_of_add_eq_zero_left (by rw [← two_smul ℕ,gap_two])

end Delta
end
end CasselsRelations.Arith
