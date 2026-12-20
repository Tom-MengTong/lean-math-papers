module

public import CasselsArithmetic.ThetaGlobal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (a : W.a₁ = 0) (b : W.a₃ = 0)

theorem right_connect [DecidableEq K]
    (β : Isogeny (V⁄K).toAffine (W⁄K).toAffine) (e : β = ψ.dual.baseChange K)
    (f : (ofIsogeny ψ.dual).KerCoeff →+ (ofIsogeny β).KerCoeff)
    (hf : ∀ g x, f (absoluteGaloisGroupMap ι g • x) = g • f x)
    (k : ∀ x, (f x).val = V.pointCoeffBaseChange ι x.val) (T : W.toAffine.Point) :
    explicitMap1 _ _ _ _ (absoluteGaloisGroupMap ι) f continuous_of_discreteTopology hf
      (ψ.dual.kummerMap T) = β.kummerMap (W.toAffine.pointMap K T) := by
  subst β
  have eq : f = ψ.dual.kerCoeffBaseChange ι :=
    AddMonoidHom.ext fun x => Subtype.ext ((k x).trans (ψ.dual.coe_kerCoeffBaseChange ι x).symm)
  subst f
  rw [← ψ.dual.kerRes_kummerMap ι,ψ.dual.kerRes_eq_explicitMap1 ι]

theorem marked_res (v : Place) (T : W.toAffine.Point) :
    (localArgument ψ τ v (connecting ψ.dual (L:=Loc) τ T)).val =
      (ψ.baseChange (Loc v)).dual.kummerMap (W.toAffine.pointMap (Loc v) T) := by
  rw [localArgument_val]
  exact right_connect ψ (τ v) _ (Isogeny.dual_map ψ (algebraMap ℚ (Loc v))).symm
    (rightChange ψ (τ v)) (rightChange_smul ψ (τ v)) (fun _ => rfl) T

include d ι in
theorem marked_line [DecidableEq K] (T : W.toAffine.Point) (n : T ≠ 0)
    (kill : (ofIsogeny ψ).pointMap T = 0)
    (x : (ofIsogeny (ψ.baseChange K)).KerCoeff) :
    x.val = 0 ∨ x.val = (W⁄K).basePointCoeff (W.toAffine.pointMap K T) := by
  have p : W.basePointCoeff T ∈ (ofIsogeny ψ).pointCoeffMap.ker := by
    change (ofIsogeny ψ).pointCoeffMap (W.basePointCoeff T) = 0
    rw [Isogeny.Hom.pointCoeffMap_basePointCoeff,kill,map_zero]
  let z := ψ.kerCoeffBaseChange ι ⟨_,p⟩
  have ez : z.val = (W⁄K).basePointCoeff (W.toAffine.pointMap K T) :=
    (ψ.coe_kerCoeffBaseChange ι _).trans (W.pointCoeffBaseChange_basePointCoeff ι T)
  have nz : z ≠ 0 := by
    intro h
    rw [h,ZeroMemClass.coe_zero] at ez
    have e := (map_eq_zero_iff _ (W⁄K).basePointCoeff_injective).mp ez.symm
    rcases T with _|⟨x,y,H⟩
    · exact n rfl
    rw [pointMap_some] at e
    exact Point.some_ne_zero _ e
  by_cases h : x = 0
  · exact .inl (congrArg Subtype.val h)
  have card := (ψ.baseChange K).natCard_kerCoeff_eq_degree.trans ((local_degree ψ K).trans d)
  exact .inr ((congrArg Subtype.val (two_ext card (iff_of_false h nz))).trans ez)

end
end CasselsRelations.Arith
