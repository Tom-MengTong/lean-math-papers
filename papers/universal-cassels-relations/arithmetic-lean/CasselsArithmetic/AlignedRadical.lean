module

public import CasselsArithmetic.ReadSurjection
public import CasselsArithmetic.MarkedTate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
section
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2)
  (h : Good r D) (c : Certified r o.d) (s : Aligned o L f D) (v : covered o r)


include h c s v in
theorem aligned_kernel :
    (fullTate ψ τ d (h.tateRight_eq_top ψ d τ)).ker =
      (ψ.selmerGroupTorsionToDual (L := Loc) τ).range :=
  (leftExact_iff_kernel ψ τ d (h.tateRight_eq_top ψ d τ)).mp (aligned_exact ψ τ d h c s v)

include h c s v in
theorem aligned_nondegenerate :
    Function.Injective (shaForm ψ τ d (real_full h ψ d)) :=
  (shaForm_injective_iff ψ τ d (real_full h ψ d)).mpr (aligned_exact ψ τ d h c s v)

end

end
end CasselsRelations.Arith
