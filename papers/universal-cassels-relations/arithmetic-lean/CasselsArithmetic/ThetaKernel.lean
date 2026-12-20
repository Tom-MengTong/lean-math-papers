module

public import CasselsArithmetic.ThetaHalf

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] {W : WeierstrassCurve K} [W.IsElliptic]
  {m : ℕ} {u : IsUnit (m : K)}
local notation "G" => AbsoluteGaloisGroup K
local notation "M" => W.TorsionCoeff m
local notation "U" => UnitsCoeff K

namespace ThetaWeight
variable (A : ThetaWeight W m)

theorem on_half [DecidableEq K] (e : A.Weil u) (d : m = 2)
    (T : W.toAffine.Point) (ht : T+T = 0) (f : Z1 G M)
    (hf : ∀ g h : G, (g • f.val h).val = 0 ∨ (g • f.val h).val = W.basePointCoeff T) :
    A.q (H1pi G M f) = W.torsionWeilBrauerPairing m u (H1pi G M f) (W.kummerMap m u T) := by
  obtain ⟨P,hP⟩ := (W.kummerShortExact m u).proj_surjective (W.basePointCoeff T)
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at hP
  rw [symmetric_weil,kummerMap_eq_H1pi u hP]
  refine A.half_formula e f _ P (fun g => coe_kummerCocycle hP g) ?_
  have k : -((2:ℕ) • P) = W.basePointCoeff T := by
    rw [← d,hP,← map_neg,neg_eq_of_add_eq_zero_left ht]
  rw [k]
  exact hf

variable {V : WeierstrassCurve K} [V.IsElliptic] (φ : Isogeny W.toAffine V.toAffine)

theorem line_value [CharZero K] [DecidableEq K] {A : ThetaWeight W φ.degree} {u : IsUnit (φ.degree : K)}
    (i : A.Weil u) (d : φ.degree = 2) (T : W.toAffine.Point) (ht : T+T = 0)
    (H : ∀ t : (ofIsogeny φ).KerCoeff, t.val = 0 ∨ t.val = W.basePointCoeff T)
    (x : rawKernel φ) :
    A.q (thetaIn φ x) = φ.kerWeilBrauerPairing u x (φ.dual.kummerMap T) := by
  rw [← φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap u T,
    φ.kerWeilBrauerPairing_explicitCoeff1_torsionCoeffToDualKerCoeff]
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    unfold thetaIn
    rw [explicitCoeff1_mk]
    apply A.on_half i d T ht
    intro g h
    erw [cocyclesMap1_apply]
    change (g • φ.kerCoeffToTorsionCoeff (z.val h)).val = 0 ∨
      (g • φ.kerCoeffToTorsionCoeff (z.val h)).val = W.basePointCoeff T
    rw [coe_smul_torsionCoeff,Isogeny.coe_kerCoeffToTorsionCoeff]
    rcases H (z.val h) with k|k
    · exact .inl (by rw [k,smul_zero])
    · exact .inr (by rw [k,smul_basePointCoeff])
end ThetaWeight

end
end CasselsRelations.Arith
