module

public import CasselsArithmetic.BoundaryRestriction
public import CasselsArithmetic.TupleQuotient

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

section
variable {L : Type} [Field L] [CharZero L] {A B : WeierstrassCurve L}
    [A.IsElliptic] [B.IsElliptic] (φ : Isogeny A.toAffine B.toAffine)

/-- A cohomology lift requires exactly vanishing of the degree-one boundary. -/
theorem delta_iff (x : rawKernel φ.dual) :
    φ.torsionShortExact.explicitDelta1 x = 0 ↔
      x ∈ (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology).range := by
  have e := φ.torsionShortExact.explicitLongExact_H1C
  rw [Isogeny.torsionShortExact_projDistribMulActionHom] at e
  rw [e,AddMonoidHom.mem_ker]

/-- The ordinary Kummer class of the same point provides a local lift. -/
theorem delta_of_point [DecidableEq L] (x : rawKernel φ.dual) (h : kernelClass φ.dual x = 0) :
    φ.torsionShortExact.explicitDelta1 x = 0 := by
  have k : x ∈ φ.dual.kummerMap.range := by
    rw [Isogeny.range_kummerMap,AddMonoidHom.mem_ker]
    exact h
  obtain ⟨P,rfl⟩ := k
  have u : IsUnit (φ.degree : L) := isUnit_iff_ne_zero.mpr (by
    exact_mod_cast φ.degree_ne_zero)
  exact (delta_iff φ _).mpr
    ⟨A.kummerMap φ.degree u P, φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap u P⟩

end
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine)
  {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

theorem restricted_zero [DecidableEq K] (x : rawKernel ψ.dual)
    (hx : V.pointRes ι (kernelClass ψ.dual x) = 0) :
    obstructionRes ψ ι (ψ.torsionShortExact.explicitDelta1 x) = 0 := by
  rw [restrict_delta]
  exact delta_of_point _ _ ((rightRes_point ψ ι x).symm.trans hx)

/-- All finite places and the real place. The lift at each place is supplied
by the Selmer condition. No global lift is assumed. -/
theorem boundary_local (τ : Places) (x : ψ.dual.selmerGroup (L := Loc) τ) (v : Place) :
    obstructionRes ψ (τ v) (ψ.torsionShortExact.explicitDelta1 x.val) = 0 := by
  have hx := (ψ.dual.mem_selmerGroup_iff (L := Loc) τ).mp x.property
  exact restricted_zero ψ (τ v) x.val
    ((V.mem_shafarevichTateGroup_iff (L := Loc) τ).mp hx v)

theorem liftDomain_iff (τ : Places) (x : ψ.dual.selmerGroup (L := Loc) τ) :
    x ∈ liftDomain ψ τ ↔ ψ.torsionShortExact.explicitDelta1 x.val = 0 :=
  (delta_iff ψ x.val).symm

end
end CasselsRelations.Arith
