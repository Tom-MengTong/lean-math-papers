import SignedCurve
import CasselsArithmetic.SelmerPlaces
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Tower
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! Change from the finite-plus-real presentation of local conditions to
the single family used for cup products. The comparison is in the ambient
global H^1 for every level, not just a comparison of cardinalities. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith
open TauCeti ContCohomology
namespace FourSelmer.Split
open FourSelmer.Tier
variable (X : WeierstrassCurve ℚ)

theorem transfer {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (i : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (f : K →ₐ[ℚ] L) {c : H1 (AbsoluteGaloisGroup ℚ) X.PointCoeff}
    (h : X.pointRes i c = 0) : X.pointRes j c = 0 := by
  let _ : Algebra K L := f.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  let t : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  exact (X.pointRes_pointRes_eq_zero_iff i t j).mp (by rw [h,map_zero])

theorem local_equiv {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (i : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (f : K ≃ₐ[ℚ] L) (c : H1 (AbsoluteGaloisGroup ℚ) X.PointCoeff) :
    X.pointRes i c = 0 ↔ X.pointRes j c = 0 :=
  ⟨transfer X i j f.toAlgHom, transfer X j i f.symm.toAlgHom⟩

attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (v : CasselsRelations.Arith.Place) : Algebra ℚ (Loc v) := DivisionRing.toRatAlgebra
local instance (p : ℕ) [Fact p.Prime] : Algebra ℚ ℚ_[p] := DivisionRing.toRatAlgebra

variable (τ : Pick.QFinPlaces) (σ : Pick.QRealPlace) (ρ : Places)
local notation "s" => (fun _ : Unit => σ)

theorem everywhere :
    localSha X τ s = X.shafarevichTateGroup (L:=Loc) ρ := by
  ext c
  rw [localSha,AddSubgroup.mem_inf,X.mem_shafarevichTateGroup_iff,
    X.mem_shafarevichTateGroup_iff]
  refine Iff.trans ?_ (X.mem_shafarevichTateGroup_iff (L:=Loc) ρ).symm
  let e := Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)
  have f (p : Nat.Primes) :
      X.pointRes (τ (e.symm p)) c = 0 ↔ X.pointRes (ρ (.finite p.val p.property)) c = 0 := by
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact local_equiv X _ _ (Padic.adicCompletionEquiv ℤ p).symm.toAlgEquiv c
  have g : X.pointRes σ c = 0 ↔ X.pointRes (ρ .real) c = 0 :=
    local_equiv X _ _ (AlgEquiv.refl : ℝ ≃ₐ[ℚ] ℝ) c
  constructor
  · rintro ⟨u,v⟩ (_|⟨p,hp⟩)
    · exact g.mp (v ())
    exact (f ⟨p,hp⟩).mp (u _)
  intro h
  refine ⟨?_,fun _ => g.mpr (h _)⟩
  intro v
  obtain ⟨p,rfl⟩ := e.symm.surjective v
  exact (f p).mpr (h _)

theorem sel_eq (m : ℕ) :
    sel X τ s m = X.selmerGroup (L:=Loc) ρ m := by
  rw [Tier.sel_eq,everywhere X τ σ ρ]
  ext x
  exact (X.mem_selmerGroup_iff ρ m).symm

#print axioms everywhere
#print axioms sel_eq
end FourSelmer.Split
