module

public import CasselsArithmetic.LocalObstruction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- A global dual Selmer class provides an allowed argument at every place. -/
def localArgument (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (v : Place) :
    ψ.dual.selmerGroup (L := Loc) τ →+ (ψ.baseChange (Loc v)).dual.kummerMap.range := by
  let A := ((ψ.dual.kerRes (τ v)).comp (ψ.dual.selmerGroup (L := Loc) τ).subtype)
  have f := A.codRestrict (ψ.dual.baseChange (Loc v)).kummerMap.range fun x =>
    (ψ.dual.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap (L := Loc) τ).mp x.property v
  have e : (ψ.baseChange (Loc v)).dual = ψ.dual.baseChange (Loc v) :=
    (Isogeny.dual_map ψ (algebraMap ℚ (Loc v))).symm
  rw [e]
  exact f

omit [W.IsElliptic] [V.IsElliptic] in
theorem local_degree (K : Type) [Field K] [CharZero K] :
    (ψ.baseChange K).degree = ψ.degree := Isogeny.degree_map ψ (algebraMap ℚ K)

abbrev LocalError (ψ : Isogeny W.toAffine V.toAffine) (v : Place) :=
  H1 (AbsoluteGaloisGroup (Loc v)) (ofIsogeny (ψ.baseChange (Loc v))).KerCoeff ⧸
    (ψ.baseChange (Loc v)).kummerMap.range

/-- Includes the real place, without choosing an invariant on its H². -/
def testCup (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) (v : Place) :=
  (cupError (ψ.baseChange (Loc v)) ((local_degree ψ _).trans d)).compl₂
    (localArgument ψ τ v)

variable (p : ℕ) [Fact p.Prime]
abbrev finitePlace (p : ℕ) [Fact p.Prime] := Place.finite p Fact.out

theorem padic_onto : Function.Surjective (tateError (ψ.baseChange ℚ_[p])
    ((local_degree ψ _).trans d)) := tateError_onto _ _

/-- One finite-place contribution to a functional on the global dual Selmer group. -/
def testAt (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (p : ℕ) [Fact p.Prime] : LocalError ψ (finitePlace p) →+
      (ψ.dual.selmerGroup (L := Loc) τ →+ ZMod 2) :=
  let e := (local_degree ψ ℚ_[p]).trans d
  let a := tateError (ψ.baseChange ℚ_[p]) e
  (AddMonoidHom.compHom (ZMod.ringEquivCongr e).toAddMonoidHom).comp
    (a.compl₂ (localArgument ψ τ (finitePlace p)))

end
end CasselsRelations.Arith
