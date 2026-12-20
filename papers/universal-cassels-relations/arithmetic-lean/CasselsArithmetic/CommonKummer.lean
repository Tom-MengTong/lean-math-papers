module

public import CasselsArithmetic.CommonFour

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti TauCeti.ContCohomology

variable {W V : WeierstrassCurve ℚ}
def intoFour (W : WeierstrassCurve ℚ) : W.TorsionCoeff 2 →+ W.TorsionCoeff 4 where
  toFun z := ⟨z.val,by
    rw [AddSubgroup.torsionBy.nsmul_iff,show (4:ℕ) = 2*2 by rfl,mul_smul,
      AddSubgroup.torsionBy.nsmul_iff.mp z.property,smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem intoFour_inj (W : WeierstrassCurve ℚ) : Function.Injective (intoFour W) :=
  fun _ _ e => Subtype.ext (congrArg (fun P : W.TorsionCoeff 4 => P.val) e)

def restrictTwo (f : W.TorsionCoeff 4 ≃+ V.TorsionCoeff 4) :
    W.TorsionCoeff 2 →+ V.TorsionCoeff 2 where
  toFun z := ⟨(f (intoFour W z)).val,by
    have l : (2:ℕ) • z = 0 :=
      Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp z.property)
    rw [AddSubgroup.torsionBy.nsmul_iff,← AddSubgroup.coe_nsmul,← map_nsmul,
      ← map_nsmul,l,map_zero,map_zero,AddSubgroup.coe_zero]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem restriction (f : W.TorsionCoeff 4 ≃+ V.TorsionCoeff 4) (z : W.TorsionCoeff 2) :
    intoFour V (restrictTwo f z) = f (intoFour W z) := rfl

theorem restrict_bijective (f : W.TorsionCoeff 4 ≃+ V.TorsionCoeff 4) :
    Function.Bijective (restrictTwo f) := by
  constructor
  · intro x y eq
    apply intoFour_inj W
    apply f.injective
    rw [← restriction,← restriction,eq]
  · intro y
    exact ⟨restrictTwo f.symm y,intoFour_inj V (by rw [restriction,restriction,AddEquiv.apply_symm_apply])⟩

variable {r s : Row} {D : ℕ} {g : Closure}
variable [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
variable (h : Good r D) (k : Good s D) (hg : g^2 = 5)

def matchTwo (h : Good r D) (k : Good s D) (hg : g^2 = 5) :
    (Xcurve r D).TorsionCoeff 2 →+[AbsoluteGaloisGroup ℚ] (Xcurve s D).TorsionCoeff 2 where
  toAddMonoidHom := restrictTwo (matchFour h k hg)
  map_smul' σ P := by
    apply intoFour_inj _
    exact match_action h k hg σ (intoFour _ P)

theorem matchTwo_bijective : Function.Bijective (matchTwo h k hg) :=
  restrict_bijective _

def rationalT (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] : (Xcurve r D).toAffine.Point :=
  .some 0 0 (by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    simp [Xcurve,model])

theorem half_base : (2:ℕ) • (halfT h hg : (Xcurve r D).PointCoeff) =
    (Xcurve r D).basePointCoeff (rationalT r D) := by
  rw [two_smul,← AddSubgroup.coe_add,double_halfT,rationalT,basePointCoeff_some]
  apply congrArg (Xcurve r D).pointCoeffEquiv
  erw [Point.some.injEq,map_zero]
  exact ⟨rfl,rfl⟩

theorem cocycle_into (σ : AbsoluteGaloisGroup ℚ) :
    intoFour (Xcurve r D) (WeierstrassCurve.kummerCocycle (half_base h hg) σ) =
      σ • halfT h hg - halfT h hg := by
  apply Subtype.ext
  exact WeierstrassCurve.coe_kummerCocycle (half_base h hg) σ

theorem common_kummer :
    explicitCoeff1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)
      (matchTwo h k hg) continuous_of_discreteTopology
      ((Xcurve r D).kummerMap 2 (two_unit ℚ) (rationalT r D)) =
    (Xcurve s D).kummerMap 2 (two_unit ℚ) (rationalT s D) := by
  rw [kummerMap_eq_H1pi _ (half_base h hg),kummerMap_eq_H1pi _ (half_base k hg)]
  rw [QuotientAddGroup.mk'_apply,explicitCoeff1_mk,QuotientAddGroup.mk'_apply]
  refine congrArg _ (Subtype.ext (funext fun σ =>
    (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ σ).trans ?_))
  apply intoFour_inj _
  change intoFour _ (restrictTwo (matchFour h k hg)
    (WeierstrassCurve.kummerCocycle (half_base h hg) σ)) =
      intoFour _ (WeierstrassCurve.kummerCocycle (half_base k hg) σ)
  rw [restriction,cocycle_into,cocycle_into,match_cocycle]

end
end CasselsRelations.Arith
