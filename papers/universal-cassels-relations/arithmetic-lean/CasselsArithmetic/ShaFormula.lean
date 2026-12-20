module

public import CasselsArithmetic.FourEquality
public import CasselsArithmetic.ShaRestriction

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
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)


variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
  (u v : ψ.dual.shafarevichTateGroupKer (L := Loc) τ)

/-- Use arbitrary Selmer lifts of the two Sha classes on the isogeny side,
then the ordinary four-torsion formula with line representatives. -/
def ShaValue (t : AddCircle (1:ℚ)) : Prop :=
  ∃ x y : ψ.dual.selmerGroup (L := Loc) τ,
    ψ.dual.selmerShaMap (L := Loc) τ x = u ∧ ψ.dual.selmerShaMap (L := Loc) τ y = v ∧
    LineValue ψ τ x.val y.val t

theorem sha_iff (t : AddCircle (1:ℚ)) :
    ShaValue ψ τ u v t ↔ quotientValue ψ τ d s u v = t := by
  constructor
  · rintro ⟨x,y,rfl,rfl,w⟩
    exact (quotient_eval ψ τ d s x y).trans ((line_iff ψ τ d x y s t).mp w)
  obtain ⟨x,rfl⟩ := ψ.dual.selmerShaMap_surjective (L := Loc) τ u
  obtain ⟨y,rfl⟩ := ψ.dual.selmerShaMap_surjective (L := Loc) τ v
  rw [quotient_eval]
  exact fun h => ⟨x,y,rfl,rfl,(line_iff ψ τ d x y s t).mpr h⟩

include d s in
theorem sha_unique : ∃! t, ShaValue ψ τ u v t :=
  ⟨quotientValue ψ τ d s u v,(sha_iff ψ τ d s u v _).mpr rfl,
    fun t w => ((sha_iff ψ τ d s u v t).mp w).symm⟩

/-- Comparison with any external pairing specified by the ordinary [4]
evaluation rule. This rule uses V alone. It is not a claim that the
general Cassels–Tate construction has been formalized. -/
def OrdinaryRule (V : WeierstrassCurve ℚ) [V.IsElliptic] (τ : Places)
    (B : V.shafarevichTateGroup (L := Loc) τ →
      V.shafarevichTateGroup (L := Loc) τ → AddCircle (1:ℚ)) : Prop :=
  ∀ {m : ℕ} (x y : V.selmerGroup (L := Loc) τ m) (t : AddCircle (1:ℚ)),
    FourValue V τ x y t →
    B (V.selmerShaMap (L := Loc) τ m x).val (V.selmerShaMap (L := Loc) τ m y).val = t

set_option maxHeartbeats 1200000 in
theorem restrict_sha
    (B : V.shafarevichTateGroup (L := Loc) τ →
      V.shafarevichTateGroup (L := Loc) τ → AddCircle (1:ℚ)) (rule : OrdinaryRule V τ B) :
    B u.val v.val = quotientValue ψ τ d s u v := by
  obtain ⟨x,rfl⟩ := ψ.dual.selmerShaMap_surjective (L := Loc) τ u
  obtain ⟨y,rfl⟩ := ψ.dual.selmerShaMap_surjective (L := Loc) τ v
  have k := rule _ _ _ (ordinary ψ τ d x y (line_exists ψ τ d x y s))
  erw [sha_inclusion ψ τ x,sha_inclusion ψ τ y] at k
  exact k.trans (quotient_eval ψ τ d s x y).symm

end MS

end
end CasselsRelations.Arith
