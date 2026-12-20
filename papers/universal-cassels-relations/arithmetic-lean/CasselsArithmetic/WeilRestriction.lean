module

public import CasselsArithmetic.MiddleRestriction
public import CasselsArithmetic.ArgumentTransport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine)
  {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

/-- Compatibility with any equal index for torsion at the target. -/
theorem reindex_weil {m n : ℕ} (e : n = m) (u : IsUnit (m : ℚ)) (v : IsUnit (n : K))
    (f : W.TorsionCoeff m →+ (W⁄K).TorsionCoeff n)
    (s : ∀ g x, f (absoluteGaloisGroupMap ι g • x) = g • f x)
    (h : ∀ x, (f x).val = W.pointCoeffBaseChange ι x.val)
    (a b : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff m)) :
    brBaseChange ℚ K (W.torsionWeilBrauerPairing m u a b) =
      (W⁄K).torsionWeilBrauerPairing n v
        (explicitMap1 _ _ _ _ (absoluteGaloisGroupMap ι) f continuous_of_discreteTopology s a)
        (explicitMap1 _ _ _ _ (absoluteGaloisGroupMap ι) f continuous_of_discreteTopology s b) := by
  subst n
  have hf : f = W.torsionCoeffBaseChange ι m :=
    AddMonoidHom.ext fun x => Subtype.ext ((h x).trans (W.coe_torsionCoeffBaseChange ι m x).symm)
  subst f
  rw [W.brBaseChange_torsionWeilBrauerPairing m u ι, W.torsionRes_eq_explicitMap1 ι]

omit [V.IsElliptic] in
theorem restrict_middle_weil (u : IsUnit (ψ.degree : ℚ))
    (v : IsUnit ((ψ.baseChange K).degree : K)) (a b : rawMiddle ψ) :
    brBaseChange ℚ K (W.torsionWeilBrauerPairing ψ.degree u a b) =
      (W⁄K).torsionWeilBrauerPairing (ψ.baseChange K).degree v
        (middleRes ψ ι a) (middleRes ψ ι b) :=
  reindex_weil (W := W) ι (local_degree ψ K) u v
    (middleChange ψ ι) (middleChange_smul ψ ι) (fun _ => rfl) a b

/-- Localize the isogeny cup product when the right input has a global lift.
The comparison runs through the full torsion pairing on the source curve. -/
theorem restrict_ker_weil (u : IsUnit (ψ.degree : ℚ))
    (v : IsUnit ((ψ.baseChange K).degree : K)) (a : rawKernel ψ) (b : rawMiddle ψ) :
    brBaseChange ℚ K (ψ.kerWeilBrauerPairing u a (rawOut ψ b)) =
      (ψ.baseChange K).kerWeilBrauerPairing v (ψ.kerRes ι a) (rightRes ψ ι (rawOut ψ b)) := by
  rw [middle_out, (ψ.baseChange K).kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  change brBaseChange ℚ K (ψ.kerWeilBrauerPairing u a
    (explicitCoeff1 _ _ ψ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology b)) = _
  rw [ψ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  exact (restrict_middle_weil ψ ι u v (rawIn ψ a) b).trans
    (congrArg (fun c => (W⁄K).torsionWeilBrauerPairing (ψ.baseChange K).degree v c (middleRes ψ ι b))
      (middle_in ψ ι a))

end
end CasselsRelations.Arith
