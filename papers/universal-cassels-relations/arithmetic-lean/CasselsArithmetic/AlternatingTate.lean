module

public import CasselsArithmetic.XTheta
public import CasselsArithmetic.SharedRadical

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)

open Primes CasselsRelations.Frame

variable {r : Row} {D n : ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2) (h : Good r D)

/-- No choice of quadratic refinement or lifting hypothesis is required on a good row. -/
theorem Good.sum_alternating (x : ψ.dual.selmerGroup (L := Loc) τ) :
    fullTate ψ τ d (h.tateRight_eq_top ψ d τ) x x = 0 :=
  fullTate_alternating ψ τ d rfl rfl (rationalT r D) h.only_two.2.1
    h.only_two.2.2.1 (kills_mark ψ d h.only_two.2) (real_full h ψ d) _ x

theorem Good.sha_alternating (x : ShaDefect ψ τ d) :
    shaForm ψ τ d (real_full h ψ d) x x = 0 := by
  obtain ⟨y,rfl⟩ := obstruction_onto ψ τ d x
  rw [shaForm_eval]
  exact h.sum_alternating ψ τ d y

theorem Good.matrix_alternating (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ) :
    tateMatrix ψ τ d (real_full h ψ d) l ∈ alternating n :=
  fun x => h.sum_alternating ψ τ d (l x)

include h in
theorem Good.diagonal_sums (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ)
    (a : Fin n → ∀ v, LocalError ψ v) (e : TestRows ψ τ d l a) :
    ∀ i, ∑ᶠ p, tateTerms ψ τ d (a i) p (l (unitVec i)) = 0 :=
  (tateMatrix_tests ψ τ d (real_full h ψ d) l a e).2.2.mp (h.matrix_alternating ψ τ d l)

end
end CasselsRelations.Arith
