module

public import CasselsArithmetic.DeltaPlace
public import CasselsArithmetic.DeltaCancel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {X : WeierstrassCurve ℚ} {K : Type} [Field K] [CharZero K]
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}

def localRep (x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)) :=
  cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap ι) (X.torsionCoeffBaseChange ι 2)
    continuous_of_discreteTopology (X.torsionCoeffBaseChange_smul ι 2) x

theorem local_class (x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)) :
    H1pi _ _ (localRep ι x) = X.torsionRes ι 2 (H1pi _ _ x) := by
  erw [X.torsionRes_eq_explicitMap1,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitMap1_mk]
  rfl

def localRaised (f : Raised x) : Raised (localRep ι x) where
  f g := X.torsionCoeffBaseChange ι 4 (f.f (absoluteGaloisGroupMap ι g))
  cont := continuous_of_discreteTopology.comp
    (f.cont.comp (absoluteGaloisGroupMap ι).continuous)
  twice g := by
    rw [← map_nsmul,f.twice,← up_base]
    unfold localRep
    erw [cocyclesMap1_apply]

def localCorrection (κ : AbsoluteGaloisGroup ℚ × AbsoluteGaloisGroup ℚ → UnitsCoeff ℚ)
    (p : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K) : UnitsCoeff K :=
  unitsCoeffBaseChange ι (κ (absoluteGaloisGroupMap ι p.1,absoluteGaloisGroupMap ι p.2))

end Delta
end
end CasselsRelations.Arith
