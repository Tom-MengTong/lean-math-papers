module

public import CasselsArithmetic.SymmetricTate
public import CasselsArithmetic.DescendPair

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

include s in
/-- Unique descent to the actual obstruction quotient. -/
theorem sha_form_exists :
    ∃! F : ShaDefect ψ τ d →+ ShaDefect ψ τ d →+ ZMod 2,
    ∀ x y, F (obstruction ψ τ d x) (obstruction ψ τ d y) =
      fullTate ψ τ d (right_of_real ψ τ d s) x y :=
  @pair_descends ↥(ψ.dual.selmerGroup (L := Loc) τ) (ShaDefect ψ τ d) (ZMod 2)
    inferInstance inferInstance inferInstance (obstruction ψ τ d) (obstruction_onto ψ τ d)
    (fullTate ψ τ d (right_of_real ψ τ d s)) (fullTate_symmetric ψ τ d s _)
    fun x h => fullTate_projected ψ τ d _ x ((obstruction_exact ψ τ d x).mp h)

def shaForm (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap) :
    ShaDefect ψ τ d →+ ShaDefect ψ τ d →+ ZMod 2 :=
  Classical.choose (sha_form_exists ψ τ d s).exists

theorem shaForm_eval (x y : ψ.dual.selmerGroup (L := Loc) τ) :
    shaForm ψ τ d s (obstruction ψ τ d x) (obstruction ψ τ d y) =
      fullTate ψ τ d (right_of_real ψ τ d s) x y :=
  Classical.choose_spec (sha_form_exists ψ τ d s).exists x y

theorem shaForm_symmetric (x y : ShaDefect ψ τ d) :
    shaForm ψ τ d s x y = shaForm ψ τ d s y x :=
  @descended_symmetric ↥(ψ.dual.selmerGroup (L := Loc) τ) (ShaDefect ψ τ d) (ZMod 2)
    inferInstance inferInstance inferInstance (obstruction ψ τ d) (obstruction_onto ψ τ d)
    (fullTate ψ τ d (right_of_real ψ τ d s)) (fullTate_symmetric ψ τ d s _)
    (shaForm ψ τ d s) (shaForm_eval ψ τ d s) x y

/-- Exactness is reduced to nondegeneracy. No injectivity is assumed in
the construction and none is claimed by this equivalence. -/
theorem shaForm_injective_iff :
    Function.Injective (shaForm ψ τ d s) ↔ LeftExact ψ τ d := by
  have e : (obstruction ψ τ d).ker = (ψ.selmerGroupTorsionToDual (L := Loc) τ).range :=
    SetLike.ext fun x => obstruction_exact ψ τ d x
  have f := @descended_injective_iff ↥(ψ.dual.selmerGroup (L := Loc) τ) (ShaDefect ψ τ d) (ZMod 2)
    inferInstance inferInstance inferInstance (obstruction ψ τ d) (obstruction_onto ψ τ d)
    (fullTate ψ τ d (right_of_real ψ τ d s)) (shaForm ψ τ d s) (shaForm_eval ψ τ d s)
  exact f.trans ((iff_of_eq (congrArg (fun A =>
    (fullTate ψ τ d (right_of_real ψ τ d s)).ker = A) e)).trans
      (leftExact_iff_kernel ψ τ d (right_of_real ψ τ d s)).symm)

theorem shaForm_size_iff [Finite (ShaDefect ψ τ d)] :
    Nat.card (tateSum ψ τ d).range = Nat.card (ShaDefect ψ τ d) ↔
      Function.Injective (shaForm ψ τ d s) :=
  (tate_image_test ψ τ d).2.2.trans (shaForm_injective_iff ψ τ d s).symm

end
end CasselsRelations.Arith
