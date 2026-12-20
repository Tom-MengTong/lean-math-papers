module

public import CasselsArithmetic.SignedFour
public import CasselsArithmetic.SignedDescent

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


open MS
variable (x y : ψ.dual.selmerGroup (L := Loc) τ)

set_option maxHeartbeats 1400000 in
/-- The inputs of the ordinary formula need not be the chosen
kernel-line representatives. -/
theorem ordinary (t : AddCircle (1:ℚ)) :
    FourValue V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (ψ.dual.selmerGroupToTorsion (L := Loc) τ y) t ↔ ZMod.toRatAddCircle 2 (form ψ τ d x y) = t := by
  refine ⟨?_,fun h => h ▸ four ψ τ d x y⟩
  rintro ⟨_,ξ,ζ,f,r,w,l,C,i,k⟩
  obtain ⟨u,a,ha,hx,rfl⟩ := line_preimage ψ τ d x ξ r
  obtain ⟨v,b,hb,hy,rfl⟩ := line_preimage ψ τ d y ζ w
  rw [← congruent ψ τ d (same_sha ψ τ x hx) (same_sha ψ τ y hy)]
  exact recover ψ τ d u v ⟨a,b,f,ha,hb,l,C,i,k⟩

include d in
theorem compare (t : AddCircle (1:ℚ)) :
    FourValue V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (ψ.dual.selmerGroupToTorsion (L := Loc) τ y) t ↔ IsoValue ψ τ d x.val y.val t :=
  (ordinary ψ τ d x y t).trans (iso ψ τ d x y t).symm

include d in
theorem unique : ∃! t, FourValue V τ (ψ.dual.selmerGroupToTorsion (L := Loc) τ x) (ψ.dual.selmerGroupToTorsion (L := Loc) τ y) t :=
  ⟨_,four ψ τ d x y,fun _ h => ((ordinary ψ τ d x y _).mp h).symm⟩

end Signed
end
end CasselsRelations.Arith
