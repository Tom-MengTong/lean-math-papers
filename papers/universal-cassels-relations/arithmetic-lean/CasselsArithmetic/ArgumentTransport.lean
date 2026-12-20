module

public import CasselsArithmetic.LocalBoundary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- Compatibility of the transported Kummer-image homomorphism with
the explicit restriction on dual kernel classes. -/
theorem argument_change (v : Place)
    (β : Isogeny (V⁄(Loc v)).toAffine (W⁄(Loc v)).toAffine)
    (e : β = ψ.dual.baseChange (Loc v))
    (f : (ofIsogeny ψ.dual).KerCoeff →+ (ofIsogeny β).KerCoeff)
    (hf : ∀ g x, f (absoluteGaloisGroupMap (τ v) g • x) = g • f x)
    (k : ∀ x, (f x).val = V.pointCoeffBaseChange (τ v) x.val)
    (A : ψ.dual.selmerGroup (L := Loc) τ →+ (ψ.dual.baseChange (Loc v)).kummerMap.range)
    (hA : ∀ x, (A x).val = ψ.dual.kerRes (τ v) x.val)
    (y : ψ.dual.selmerGroup (L := Loc) τ) :
    ((Eq.mpr (congrArg (fun γ : Isogeny (V⁄(Loc v)).toAffine (W⁄(Loc v)).toAffine =>
      ψ.dual.selmerGroup (L := Loc) τ →+ γ.kummerMap.range) e) A) y).val =
    explicitMap1 _ _ _ _ (absoluteGaloisGroupMap (τ v)) f continuous_of_discreteTopology hf y.val := by
  subst β
  have m : f = ψ.dual.kerCoeffBaseChange (τ v) :=
    AddMonoidHom.ext fun x => Subtype.ext ((k x).trans (ψ.dual.coe_kerCoeffBaseChange (τ v) x).symm)
  subst f
  exact (hA y).trans (DFunLike.congr_fun (ψ.dual.kerRes_eq_explicitMap1 (τ v)) _)

theorem localArgument_val (v : Place) (y : ψ.dual.selmerGroup (L := Loc) τ) :
    (localArgument ψ τ v y).val = rightRes ψ (τ v) y.val := by
  let A := (ψ.dual.kerRes (τ v)).comp (ψ.dual.selmerGroup (L := Loc) τ).subtype
  let f := A.codRestrict (ψ.dual.baseChange (Loc v)).kummerMap.range fun x =>
    (ψ.dual.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap (L := Loc) τ).mp x.property v
  exact argument_change ψ τ v (ψ.baseChange (Loc v)).dual
    (Isogeny.dual_map ψ (algebraMap ℚ (Loc v))).symm
    (rightChange ψ (τ v)) (rightChange_smul ψ (τ v)) (fun _ => rfl) f (fun _ => rfl) y

end
end CasselsRelations.Arith
