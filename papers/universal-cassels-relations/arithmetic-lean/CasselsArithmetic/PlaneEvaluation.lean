module

public import CasselsArithmetic.PlaneError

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

include h j d

theorem exists_witness (x y : S) :
    ∃ C, Witness r D τ (readSel ψ.dual τ ξ x) (readSel ψ.dual τ ξ y) C := by
  obtain ⟨z,hz⟩ := global_lift ψ τ d x
  obtain ⟨w,hw⟩ := global_lift ψ τ d y
  obtain ⟨a,ha⟩ := local_tuple ψ τ x z hz
  let u : Errors X := fun i => err ψ d i (a i)
  refine ⟨cups X τ u (idx X d w),idx X d z,idx X d w,
    (projection h ψ d τ ξ j z x).mpr hz,(projection h ψ d τ ξ j w y).mpr hw,
    u,fun i => (error_range h ψ d i _).mpr ⟨a i,rfl⟩,?_,rfl⟩
  exact fun i => (kummer ψ d τ i z (a i)).mpr (middle_kummer ψ τ ha i _)

/-- Every profile in the marked-plane formula gives the actual local
isogeny cups for a suitable choice of global lift and local errors. -/
theorem recover (x y : S) {C : MS.LocalBr}
    (p : Witness r D τ (readSel ψ.dual τ ξ x) (readSel ψ.dual τ ξ y) C) :
    ∃ z : rawMiddle ψ, rawOut ψ z = x.val ∧
      ∃ a, Represents ψ τ z a ∧ MS.cups ψ τ d a y = C := by
  obtain ⟨z,w,hz,hw,u,l,k,rfl⟩ := p
  obtain ⟨z,rfl⟩ := (idx X d).surjective z
  obtain ⟨w,rfl⟩ := (idx X d).surjective w
  choose a ha using fun i => (error_range h ψ d i (u i)).mp (l i)
  refine ⟨z,(projection h ψ d τ ξ j z x).mp hz,a,
    (MS.represents_iff ψ τ d z a).mpr ?_,?_⟩
  · intro i
    apply (kummer ψ d τ i z (a i)).mp
    rw [ha]
    exact k i
  · funext i
    rw [MS.cups,localArgument_val,← (projection h ψ d τ ξ j w y).mp hw,
      ← cup ψ d τ i w (a i),ha]
    rfl

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
theorem total (x y : S) {C : MS.LocalBr}
    (p : Witness r D τ (readSel ψ.dual τ ξ x) (readSel ψ.dual τ ξ y) C) :
    MS.Total C (ZMod.toRatAddCircle 2 (fullTate ψ τ d (right_of_real ψ τ d s) x y)) := by
  obtain ⟨z,hz,a,ha,rfl⟩ := recover h ψ d τ ξ j x y p
  exact MS.cup_total ψ τ d a y s hz ha

end Plane
end
end CasselsRelations.Arith
