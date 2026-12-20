module

public import CasselsArithmetic.FourCochain

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {K : Type} [Field K] [CharZero K] {W V : WeierstrassCurve K}
  [W.IsElliptic] [V.IsElliptic] (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => Isogeny.Hom.KerCoeff (ofIsogeny ψ)
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)

omit [CharZero K] in
theorem kernel_cup (u : IsUnit (ψ.degree : K)) (a : Z1 G L) (y : Z1 G R) :
    ∃ γ : Z2 G (UnitsCoeff K),
      unitsRepH2Equiv K (H2pi _ _ γ) =
        ψ.kerWeilBrauerPairing u (H1pi _ _ a) (H1pi _ _ y) ∧
      ∀ g h, γ.val (g,h) = kummerCoeffInclHom K ψ.degree
        (ψ.kerCoeffWeilPairing u (a.val g) (g • y.val h)) := by
  rw [Isogeny.kerWeilBrauerPairing_apply,h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
    Isogeny.kerH1WeilPairing_eq_explicitCup11,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitCup11_mk,explicitCoeff2_mk]
  refine ⟨_,rfl,fun g h => ?_⟩
  erw [cocyclesMap2_apply]
  rfl

include d in
/-- The point coboundary in the two-torsion lift can be lifted once
more on geometric points. Its image under [2] is fixed pointwise. -/
theorem realize_local (u : IsUnit (ψ.degree : K)) (z : Z1 G (W.TorsionCoeff ψ.degree))
    (a : Z1 G L) (y : Z1 G R) (f : G → V.PointCoeff)
    (e : ∀ g, π₁ (f g) = (z.val g).val)
    (t : ∃ U : W.PointCoeff, ∀ g : G, (z.val g).val - (a.val g).val = g • U - U) :
    ∃ (P : V.PointCoeff) (γ : Z2 G (UnitsCoeff K)),
      LocalFour V (fun g => π₂ (z.val g).val) (fun g => (y.val g).val) f P γ ∧
      unitsRepH2Equiv K (H2pi _ _ γ) =
        ψ.kerWeilBrauerPairing u (H1pi _ _ a) (H1pi _ _ y) := by
  obtain ⟨U,r⟩ := t
  obtain ⟨P,p⟩ := ψ.dual.pointCoeffMap_ofIsogeny_surjective U
  obtain ⟨γ,k,i⟩ := kernel_cup ψ u a y
  have m (g : G) : π₁ (f g - (g • P - P)) = (a.val g).val := by
    rw [map_sub,e,map_sub,map_smul,p,← r,sub_sub_cancel]
  have v (g : G) : (2:ℕ) • (f g - (g • P - P)) = 0 := by
    rw [← comp ψ d,m];exact (a.val g).property
  have l (g : G) : (2:ℕ) • (g • P - P) = π₂ (z.val g).val := by
    have w := v g
    rw [smul_sub,sub_eq_zero] at w
    rw [← w,← comp ψ d,e]
  refine ⟨P,γ,⟨fun g => ?_,l,fun g h => ?_⟩,k⟩
  · rw [show (4:ℕ) = 2*2 from rfl,mul_smul,l,← ψ.coe_torsionCoeffToDualKerCoeff]
    exact right_two ψ d _
  have b := right_two ψ d (g • y.val h)
  rw [Isogeny.Hom.coe_smul_kerCoeff] at b
  refine ⟨v g,b,?_⟩
  rw [i]
  simpa only [Isogeny.Hom.coe_smul_kerCoeff] using
    (push ψ d u _ _ (g • y.val h) (m g) (v g)).symm

end MS

end
end CasselsRelations.Arith
