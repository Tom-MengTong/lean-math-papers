module

public import CasselsArithmetic.BoundaryBrauer
public import CasselsArithmetic.RationalPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- Restriction in H² to the specified real and p-adic closures. -/
def kernelLocalization (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :
    H2 (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff →+
      ∀ v : Place, H2 (AbsoluteGaloisGroup (Loc v)) (ofIsogeny (ψ.baseChange (Loc v))).KerCoeff :=
  AddMonoidHom.pi fun v => obstructionRes ψ (K := Loc v) (τ v)

include d in
theorem kernel_to_localization {η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
    (i : Function.Bijective η)
    (y : H2 (AbsoluteGaloisGroup ℚ) (ofIsogeny ψ).KerCoeff)
    (h : kernelLocalization ψ τ y = 0) :
    brLocalization ℚ (toBrauer ψ η y) = 0 := by
  apply localization_zero
  intro v
  have e := (local_degree ψ (Loc v)).trans d
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup (Loc v))
    ((ψ.baseChange (Loc v)).natCard_kerCoeff_eq_degree.trans e) (natCard_kummerCoeff (two_unit (Loc v)))
  have r : obstructionRes ψ (K := Loc v) (τ v) y = 0 := congrFun h v
  rw [restrict_brauer ψ (K := Loc v) (τ v) i j, r, map_zero]

include d in
theorem kernel_injective_of_brauer (b : Function.Injective (brLocalization ℚ)) :
    Function.Injective (kernelLocalization ψ τ) := by
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  intro x y e
  apply sub_eq_zero.mp
  apply toBrauer_injective ψ i
  apply b
  rw [map_zero, map_zero]
  exact kernel_to_localization ψ τ d i _ (by rw [map_sub, e, sub_self])

end
end CasselsRelations.Arith
