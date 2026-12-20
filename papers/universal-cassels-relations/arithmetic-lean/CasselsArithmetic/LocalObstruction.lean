module

public import CasselsArithmetic.LocalFactor
public import CasselsArithmetic.SelmerPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)

/-- The cup-product version works over any characteristic-zero field,
including the real place. -/
def cupError (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2) :=
  let u : IsUnit (ψ.degree : K) := by rw [d];exact two_unit K
  localFactor (ψ.kerH1WeilPairing u) ψ.kummerMap.range ψ.dual.kummerMap.range
    (fun _ hx _ hy => ψ.kerH1WeilPairing_eq_zero_of_mem_range_kummerMap u hx hy)

theorem cupError_mk (x : H1 (AbsoluteGaloisGroup K) (ofIsogeny ψ).KerCoeff)
    (y : ψ.dual.kummerMap.range) :
    cupError ψ d x y = ψ.kerH1WeilPairing (by rw [d];exact two_unit K) x y.val := rfl

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Errors modulo the first Kummer image tested on the dual Kummer image. -/
def tateError (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2) :=
  let u : IsUnit (ψ.degree : K) := by rw [d];exact two_unit K
  localFactor (ψ.localTateKerWeilPairing u) ψ.kummerMap.range ψ.dual.kummerMap.range
    (fun _ hx _ hy => ψ.localTateKerWeilPairing_eq_zero_of_mem_range_kummerMap u hx hy)

theorem tateError_mk (x : H1 (AbsoluteGaloisGroup K) (ofIsogeny ψ).KerCoeff)
    (y : ψ.dual.kummerMap.range) :
    tateError ψ d x y = ψ.localTateKerWeilPairing (by rw [d];exact two_unit K) x y.val := rfl

theorem tateError_onto : Function.Surjective (tateError ψ d) := by
  have u : IsUnit (ψ.degree : K) := by rw [d];exact two_unit K
  exact localFactor_onto _ _ _
    (fun _ hx _ hy => ψ.localTateKerWeilPairing_eq_zero_of_mem_range_kummerMap u hx hy)
    (h1_killed ψ.dual (ψ.degree_dual.trans d))
    (ψ.localTateKerWeilPairing_bijective u).surjective

end
end CasselsRelations.Arith
