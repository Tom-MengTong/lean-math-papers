module

public import CasselsArithmetic.BinaryDiagonal
public import CasselsArithmetic.ShaForm
public import CasselsArithmetic.TestGrid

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
variable {n : ℕ} (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ)

def tateMatrix (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap) {n : ℕ}
    (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ) : Mix n n :=
  asMix (((fullTate ψ τ d (right_of_real ψ τ d s)).comp l).compl₂ l)

theorem tateMatrix_eval (x y : Vec n) :
    tateMatrix ψ τ d s l x y = fullTate ψ τ d (right_of_real ψ τ d s) (l x) (l y) := rfl

theorem tateMatrix_sha (x y : Vec n) :
    tateMatrix ψ τ d s l x y =
      shaForm ψ τ d s (obstruction ψ τ d (l x)) (obstruction ψ τ d (l y)) :=
  (shaForm_eval ψ τ d s (l x) (l y)).symm

theorem tateMatrix_sym (x y : Vec n) :
    tateMatrix ψ τ d s l x y = tateMatrix ψ τ d s l y x :=
  fullTate_symmetric ψ τ d s (right_of_real ψ τ d s) (l x) (l y)

theorem tateMatrix_alt :
    tateMatrix ψ τ d s l ∈ alternating n ↔
      ∀ i, tateMatrix ψ τ d s l (unitVec i) (unitVec i) = 0 :=
  diag_iff _ (tateMatrix_sym ψ τ d s l)

theorem tateMatrix_kernel (p : Function.Surjective ((obstruction ψ τ d).comp l)) :
    LeftExact ψ τ d ↔ ∀ x, tateMatrix ψ τ d s l x = 0 ↔ obstruction ψ τ d (l x) = 0 :=
  (shaForm_injective_iff ψ τ d s).symm.trans
    (@mix_kernel n (ShaDefect ψ τ d) inferInstance ((obstruction ψ τ d).comp l) p
      (((fullTate ψ τ d (right_of_real ψ τ d s)).comp l).compl₂ l) (shaForm ψ τ d s)
      fun x y => shaForm_eval ψ τ d s (l x) (l y))

/-- Allow arbitrary representatives for the rows of the matrix. -/
theorem tateMatrix_tests (a : Fin n → ∀ v, LocalError ψ v) (r : TestRows ψ τ d l a) :
    (∀ i, Function.HasFiniteSupport (tateTerms ψ τ d (a i))) ∧
    (∀ i x, tateMatrix ψ τ d s l (unitVec i) x = ∑ᶠ p, tateTerms ψ τ d (a i) p (l x)) ∧
    (tateMatrix ψ τ d s l ∈ alternating n ↔
      ∀ i, ∑ᶠ p, tateTerms ψ τ d (a i) p (l (unitVec i)) = 0) := by
  have e := fun i => fullTate_eq ψ τ d (right_of_real ψ τ d s) (l (unitVec i)) (a i) (r i)
  refine ⟨fun i => (e i).1,fun i x => (e i).2 (l x),(tateMatrix_alt ψ τ d s l).trans ?_⟩
  exact forall_congr' fun i => iff_of_eq (congrArg (· = 0) ((e i).2 (l (unitVec i))))

end
end CasselsRelations.Arith
