module

public import CasselsArithmetic.OrdinaryEquality
public import CasselsArithmetic.AlternatingTate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)

open Primes CasselsRelations.Frame MS
variable {r : Row} {D n : ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2) (h : Good r D)
  (l : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ) (x y : Vec n)

/-- The ordinary formula on the images, with no restrictions on the
choice of input representatives. -/
theorem Good.entry_ordinary_iff (t : AddCircle (1:ℚ)) :
    FourValue (model (coeffA r D) (coeffB r D)) τ
      (ψ.dual.selmerGroupToTorsion (L := Loc) τ (l x))
      (ψ.dual.selmerGroupToTorsion (L := Loc) τ (l y)) t ↔
      ZMod.toRatAddCircle 2 (tateMatrix ψ τ d (real_full h ψ d) l x y) = t :=
  four_iff ψ τ d (l x) (l y) (real_full h ψ d) t

/-- The matrix entry is the unique ordinary [4] evaluation on the
kernel line, in the normalization 1 ↦ 1/2. -/
theorem Good.entry_four_iff (t : AddCircle (1:ℚ)) :
    LineValue ψ τ (l x).val (l y).val t ↔
      ZMod.toRatAddCircle 2 (tateMatrix ψ τ d (real_full h ψ d) l x y) = t :=
  line_iff ψ τ d (l x) (l y) (real_full h ψ d) t

/-- On actual Sha classes, the same assertion allows arbitrary choices
of both Selmer preimages. -/
theorem Good.entry_sha_iff (t : AddCircle (1:ℚ)) :
    ShaValue ψ τ (ψ.dual.selmerShaMap (L := Loc) τ (l x))
        (ψ.dual.selmerShaMap (L := Loc) τ (l y)) t ↔
      ZMod.toRatAddCircle 2 (tateMatrix ψ τ d (real_full h ψ d) l x y) = t :=
  (sha_iff ψ τ d (real_full h ψ d) _ _ t).trans
    (iff_of_eq (congrArg (· = t) (quotient_eval ψ τ d (real_full h ψ d) (l x) (l y))))


end
end CasselsRelations.Arith
