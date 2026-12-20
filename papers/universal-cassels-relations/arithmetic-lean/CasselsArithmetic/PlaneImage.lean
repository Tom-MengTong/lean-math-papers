module

public import CasselsArithmetic.PlaneEvaluation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
  {E : WeierstrassCurve ℚ} [E.IsElliptic]
  (h : Good r D) (ψ : Isogeny (Xcurve r D).toAffine E.toAffine) (d : ψ.degree = 2)
  (τ : Places)
  (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (j : Function.Bijective ξ)
local notation "X" => Xcurve r D
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ

/-- The local lift condition in the plane already forces Selmer membership. -/
theorem selmer_of_tuple (z : rawMiddle ψ) {a} (p : Represents ψ τ z a) :
    rawOut ψ z ∈ S := by
  rw [ψ.dual.mem_selmerGroup_iff (L := Loc) τ,E.mem_shafarevichTateGroup_iff (L := Loc) τ]
  intro i
  have e : (X).pointRes (τ i) (pointClass ψ z) ∈ (kernelClass (ψ.baseChange (Loc i))).range :=
    ⟨a i,p i⟩
  rw [kernelClass,Isogeny.range_explicitCoeff1_kerCoeffIncl,AddMonoidHom.mem_ker] at e
  erw [rawOut,ψ.explicitCoeff1_kerCoeffIncl_torsionCoeffToDualKerCoeff,
    Isogeny.Hom.pointRes_pointH1Map,Isogeny.Hom.ofIsogeny_map,Isogeny.Hom.pointH1Map_def]
  exact e

include h d j in
theorem image_iff (x : ScalarH ℚ) :
    x ∈ (readSel ψ.dual τ ξ).range ↔ ∃ C, Witness r D τ x x C := by
  constructor
  · rintro ⟨z,rfl⟩
    exact exists_witness h ψ d τ ξ j z z
  rintro ⟨_,z,_,hz,_,u,l,k,_⟩
  obtain ⟨z,rfl⟩ := (idx X d).surjective z
  choose a ha using fun i => (error_range h ψ d i (u i)).mp (l i)
  have p : Represents ψ τ z a := by
    apply (MS.represents_iff ψ τ d z a).mpr
    intro i
    apply (kummer ψ d τ i z (a i)).mp
    rw [ha]
    exact k i
  let y : S := ⟨_,selmer_of_tuple ψ τ z p⟩
  exact ⟨y, ((projection h ψ d τ ξ j z y).mpr rfl).symm.trans hz⟩

end Plane
end
end CasselsRelations.Arith
