module

public import CasselsArithmetic.QuartaBase
public import CasselsArithmetic.QuartaWeil
public import CasselsArithmetic.QuartaSection

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quarta
open Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve ℚ} [X.IsElliptic]
    (a : X.a₁ = 0) (b : X.a₃ = 0)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "C" => SeparableClosure ℚ
local notation "L" => SeparableClosure K
local notation "Y" => (X⁄K)
set_option maxHeartbeats 1800000

theorem at_local (a' : (Y).a₁ = 0) (b' : (Y).a₃ = 0) (f : Lift x) :
    brBaseChange ℚ K ((build a b).obstruction f.a) =
      (build a' b').obstruction (loc ι f).a := by
  rw [obstruction,obstruction,brBaseChange_apply ℚ K ι,
    AddEquiv.symm_apply_apply,explicitMap2_mk]
  apply congrArg (unitsRepH2Equiv K)
  apply congrArg (fun w : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) =>
    (w : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)))
  apply Subtype.ext
  funext ⟨g,h⟩
  rw [cocyclesMap2_apply]
  dsimp only [factor,loc]
  erw [cocyclesMap1_apply,cocyclesMap1_apply,← X.torsionCoeffBaseChange_smul ι 4]
  apply Additive.toMul.injective
  apply Units.ext
  erw [toMul_unitsCoeffBaseChange ι,Units.coe_map]
  let u := f.a.val (absoluteGaloisGroupMap ι g)
  let v := absoluteGaloisGroupMap ι g • f.a.val (absoluteGaloisGroupMap ι h)
  change ι (liftVal u.val v.val) = liftVal (X.torsionCoeffBaseChange ι 4 u).val
    (X.torsionCoeffBaseChange ι 4 v).val
  erw [X.coe_torsionCoeffBaseChange ι 4,X.coe_torsionCoeffBaseChange ι 4]
  exact lift_change ι _ _

theorem diagonal {W : WeierstrassCurve K} [W.IsElliptic] (a : W.a₁ = 0) (b : W.a₃ = 0)
    {x : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)}
    (f p : Lift x) (u : ∃ P : W.PointCoeff, ∀ g,
    (p.a.val g).val = g • P - P) :
    term x p f = (build a b).obstruction f.a := by
  obtain ⟨P,h⟩ := u
  obtain ⟨l,s⟩ := section_exists a b
  have w := (build a b).polar (compatible a b) s p f
  rw [point_zero _ _ P h,sub_zero] at w
  exact w.symm

end Quarta
end
end CasselsRelations.Arith
