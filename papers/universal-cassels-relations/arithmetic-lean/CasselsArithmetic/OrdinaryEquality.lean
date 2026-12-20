module

public import CasselsArithmetic.FourRepresentatives

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)

local notation "j" => ψ.dual.selmerGroupToTorsion (L := Loc) τ
local notation "q" => ψ.dual.selmerShaMap (L := Loc) τ
variable (x y : ψ.dual.selmerGroup (L := Loc) τ)
    (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)

theorem same_sha {u : ψ.dual.selmerGroup (L := Loc) τ} (e : j u = j x) : q u = q x := by
  apply Subtype.ext
  rw [← sha_inclusion ψ τ u,← sha_inclusion ψ τ x,e]

/-- Arbitrary ordinary representatives and arbitrary zero-correction
witnesses. The evaluation predicate only refers to the ordinary curve. -/
theorem four_iff (t : AddCircle (1:ℚ)) :
    FourValue V τ (j x) (j y) t ↔
      ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y) = t := by
  refine ⟨?_,fun h => h ▸ four_value ψ τ d x y s⟩
  rintro ⟨_,ξ,ζ,f,r,w,l,C,i,k⟩
  obtain ⟨u,a,ha,hx,rfl⟩ := line_preimage ψ τ d x ξ r
  obtain ⟨v,b,hb,hy,rfl⟩ := line_preimage ψ τ d y ζ w
  rw [← quotient_eval ψ τ d s x y]
  exact (sha_iff ψ τ d s (q x) (q y) t).mp
    ⟨u,v,same_sha ψ τ x hx,same_sha ψ τ y hy,a,b,f,ha,hb,l,C,i,k⟩

include s in
theorem ordinary_isogeny (t : AddCircle (1:ℚ)) :
    FourValue V τ (j x) (j y) t ↔ IsoValue ψ τ d x.val y.val t :=
  (four_iff ψ τ d x y s t).trans (iso_iff ψ τ d x y s t).symm

include d s in
theorem four_unique : ∃! t, FourValue V τ (j x) (j y) t :=
  ⟨_,four_value ψ τ d x y s,fun t h => ((four_iff ψ τ d x y s t).mp h).symm⟩

end MS
end
end CasselsRelations.Arith
