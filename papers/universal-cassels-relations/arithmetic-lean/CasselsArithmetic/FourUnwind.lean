module

public import CasselsArithmetic.FourError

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

include d in
theorem unwind (u : IsUnit (ψ.degree : K)) (z : Z1 G (W.TorsionCoeff ψ.degree))
    (y : Z1 G R) (f : G → V.PointCoeff)
    (e : ∀ g, π₁ (f g) = (z.val g).val)
    (P : V.PointCoeff) (γ : Z2 G (UnitsCoeff K))
    (l : LocalFour V (fun g => π₂ (z.val g).val) (fun g => (y.val g).val) f P γ) :
    ∃ a : rawKernel ψ,
      kernelClass ψ a = explicitCoeff1 _ _ (W.torsionCoeffIncl ψ.degree)
        continuous_of_discreteTopology (H1pi _ _ z) ∧
      unitsRepH2Equiv K (H2pi _ _ γ) = ψ.kerWeilBrauerPairing u a (H1pi _ _ y) := by
  obtain ⟨a,t⟩ := recover_error ψ d z P l.lift
  obtain ⟨δ,j,r⟩ := kernel_cup ψ u a y
  refine ⟨_,error_image ψ z a (π₁ P) t,?_⟩
  suffices γ = δ by rw [this,j]
  apply Subtype.ext
  funext ⟨g,h⟩
  obtain ⟨p,q,w⟩ := l.cup g h
  have m : π₁ (f g - (g • P - P)) = (a.val g).val := by
    rw [map_sub,map_sub,map_smul,e,t]
  rw [w,r]
  simpa only [Isogeny.Hom.coe_smul_kerCoeff] using
    (push ψ d u _ _ (g • y.val h) m p)

omit [CharZero K] in
theorem e₂_zero_right (P : V.PointCoeff) (p : (2:ℕ) • P = 0) (q : (2:ℕ) • (0 : V.PointCoeff) = 0)
    (u : IsUnit ((2:ℕ) : K)) :
    V.torsionCoeffWeilPairing 2 u ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr p⟩
      ⟨0,AddSubgroup.torsionBy.nsmul_iff.mpr q⟩ = 0 := by
  exact map_zero _

theorem local_zero (x f : G → V.PointCoeff) (P : V.PointCoeff) (γ : Z2 G (UnitsCoeff K))
    (l : LocalFour V x (fun _ => 0) f P γ) : γ = 0 := by
  apply Subtype.ext
  funext ⟨g,h⟩
  obtain ⟨p,q,w⟩ := l.cup g h
  change _ = 0
  rw [w,e₂]
  simp only [smul_zero]
  exact (congrArg (kummerCoeffInclHom K 2) (e₂_zero_right _ p (by simp) (two_unit K))).trans (map_zero _)

end MS

end
end CasselsRelations.Arith
