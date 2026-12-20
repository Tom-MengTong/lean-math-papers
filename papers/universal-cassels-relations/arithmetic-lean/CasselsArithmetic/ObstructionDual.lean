module

public import CasselsArithmetic.ShaObstruction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

variable {T : W.toAffine.Point} (t : OnlyTwo (W := W) T)

abbrev pureScalar (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {T : W.toAffine.Point} (t : OnlyTwo (W := W) T) :=
  ψ.dual.selmerGroup (L := Loc) τ ⧸ pairSub
    (ψ.selmerGroupTorsionToDual (L := Loc) τ (middle ψ (L := Loc) τ d T))
    (image_twice _ _ (middle_twice ψ (L := Loc) τ d t))

/-- The obstruction has no unused target classes. -/
def defectIso (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {T : W.toAffine.Point} (t : OnlyTwo (W := W) T) :
    pureScalar ψ τ d t ⧸ (reducedJ ψ τ d t).range ≃+ ShaDefect ψ τ d :=
  (quotientAddEquivOfEq (pure_obstruction_exact ψ τ d t).addMonoidHom_ker_eq.symm).trans
    (quotientKerEquivOfSurjective (pureObstruction ψ τ d t) (pure_obstruction_onto ψ τ d t))

/-- The right argument is the full binary character group of the Sha quotient.
This evaluation is not asserted to be a Cassels–Tate self-pairing. -/
def obstructionPair (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    {T : W.toAffine.Point} (t : OnlyTwo (W := W) T) :
    pureScalar ψ τ d t →+ (ShaDefect ψ τ d →+ ZMod 2) →+ ZMod 2 :=
  evalDefect (pureObstruction ψ τ d t)

theorem left_radical (x : pureScalar ψ τ d t) :
    (∀ χ, obstructionPair ψ τ d t x χ = 0) ↔ x ∈ (reducedJ ψ τ d t).range :=
  (binary_separate (pureObstruction ψ τ d t) (defect_two ψ τ d) x).trans
    (pure_obstruction_exact ψ τ d t x)

theorem right_radical (χ : ShaDefect ψ τ d →+ ZMod 2) :
    (∀ x, obstructionPair ψ τ d t x χ = 0) ↔ χ = 0 := by
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := pure_obstruction_onto ψ τ d t y
    exact h x
  · rintro rfl x
    exact map_zero _

end
end CasselsRelations.Arith
