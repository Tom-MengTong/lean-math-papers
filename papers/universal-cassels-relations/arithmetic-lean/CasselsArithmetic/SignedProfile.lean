module

public import CasselsArithmetic.SignedError
public import CasselsArithmetic.SignedIso

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

open Plane (idx Coh)

/-- A profile in the E[2] plane computing the opposite pairing on X.
Only the real cup must vanish in the definition. -/
def Profile (r : Row) (D : ℕ) [(E r D).IsElliptic] (τ : Places)
    (x y : ScalarH ℚ) (C : MS.LocalBr) : Prop :=
  ∃ z w : Coh (E r D) 2,
    tests (markedTest r D) z = x ∧ tests (markedTest r D) w = y ∧
    ∃ u : Plane.Errors (E r D),
      (∀ i, read r D (Loc i) (u i) = 0) ∧
      (∀ i, (E r D).torsionRes (τ i) 2 z - u i ∈ (ordMap (E r D) (Loc i)).range) ∧
      Plane.cups (E r D) τ u w = C ∧ C .real = 0

variable {r : Row} {D : ℕ} [(E r D).IsElliptic]
  {V : WeierstrassCurve ℚ} [V.IsElliptic]
  (h : Good r D) (ψ : Isogeny (E r D).toAffine V.toAffine) (d : ψ.degree = 2)
  (τ : Places)
  (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (j : Function.Bijective ξ)
local notation "X" => E r D
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ

include h j d

theorem exists_profile (x y : S) :
    ∃ C, Profile r D τ (readSel ψ.dual τ ξ x) (readSel ψ.dual τ ξ y) C := by
  obtain ⟨z,hz,a,ha,a0⟩ := normalize ψ τ d x
  obtain ⟨w,hw⟩ := global_lift ψ τ d y
  let u : Plane.Errors X := fun i => err ψ d i (a i)
  refine ⟨Plane.cups X τ u (idx X d w),idx X d z,idx X d w,
    (projection h ψ d τ ξ j z x).mpr hz,(projection h ψ d τ ξ j w y).mpr hw,
    u,fun i => (error_range h ψ d i _).mpr ⟨a i,rfl⟩,?_,rfl,?_⟩
  · exact fun i => (kummer ψ d τ i z (a i)).mpr (middle_kummer ψ τ ha i _)

  unfold Plane.cups
  rw [show u .real = err ψ d .real (a .real) from rfl,cup,a0,map_zero]
  rfl

/-- Every profile in the marked-plane formula gives the actual local
isogeny cups for a suitable choice of global lift and local errors. -/
theorem recover_profile (x y : S) {C : MS.LocalBr}
    (p : Profile r D τ (readSel ψ.dual τ ξ x) (readSel ψ.dual τ ξ y) C) :
    ∃ z : rawMiddle ψ, rawOut ψ z = x.val ∧
      ∃ a, Represents ψ τ z a ∧ MS.cups ψ τ d a y = C := by
  obtain ⟨z,w,hz,hw,u,l,k,rfl,_⟩ := p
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


theorem profile_total (x y : S) {C : MS.LocalBr}
    (p : Profile r D τ (readSel ψ.dual τ ξ x) (readSel ψ.dual τ ξ y) C) :
    MS.Total C (ZMod.toRatAddCircle 2 (form ψ τ d x y)) := by
  obtain ⟨z,hz,a,ha,rfl⟩ := recover_profile h ψ d τ ξ j x y p
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := p
  exact total ψ τ d hz ha t

end Signed
end
end CasselsRelations.Arith
