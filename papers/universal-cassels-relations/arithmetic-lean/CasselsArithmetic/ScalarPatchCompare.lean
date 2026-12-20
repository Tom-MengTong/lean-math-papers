module

public import CasselsArithmetic.FourLocal
public import CasselsArithmetic.ResTwo

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "B" => ψ.dual.selmerGroup (L := Loc) τ
local notation "A" => ψ.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {K : Type} [Field K] [CharZero K]
  (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
  (u : IsUnit (ψ.degree : ℚ)) (v : IsUnit ((ψ.baseChange K).degree : K))
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "H" => AbsoluteGaloisGroup K

theorem neg_change :
    unitsCoeffBaseChange ι (kummerCoeffInclHom ℚ 2 mu2NegOne) =
      kummerCoeffInclHom K 2 mu2NegOne := by
  apply Additive.toMul.injective
  erw [toMul_unitsCoeffBaseChange, kummerCoeffInclHom_apply,
    kummerCoeffInclHom_apply,toMul_kummerCoeffIncl,toMul_kummerCoeffIncl]
  apply Units.ext
  erw [Units.coe_map,toMul_mu2NegOne,toMul_mu2NegOne]
  exact (show ι (-1) = -1 by rw [map_neg,map_one])

include d in
theorem coefficients (a : (ofIsogeny ψ).KerCoeff) (b : (ofIsogeny ψ.dual).KerCoeff) :
    unitsCoeffBaseChange ι
        (kummerCoeffInclHom ℚ ψ.degree (ψ.kerCoeffWeilPairing u a b)) =
      kummerCoeffInclHom K (ψ.baseChange K).degree
        ((ψ.baseChange K).kerCoeffWeilPairing v (ψ.kerCoeffBaseChange ι a)
          (rightChange ψ ι b)) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have ha' : ψ.kerCoeffBaseChange ι a ≠ 0 := by
    intro h
    apply ha
    apply Subtype.ext
    apply (base_zero ι a.val).mp
    rw [← ψ.coe_kerCoeffBaseChange ι a,h]
    rfl
  have hb' : rightChange ψ ι b ≠ 0 := by
    intro h
    apply hb
    apply Subtype.ext
    apply (base_zero ι b.val).mp
    exact congrArg Subtype.val h
  have e := (local_degree ψ K).trans d
  rw [MS.neg_unit d _ (MS.nonzero_pair ψ d u a b ha hb),
    MS.neg_unit e _ (MS.nonzero_pair _ e v _ _ ha' hb')]
  exact neg_change ι

end ScalarPatch
end
end CasselsRelations.Arith
