module

public import CasselsArithmetic.ShaForm
public import CasselsArithmetic.BinaryCountDual

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace CharacterLift
open Primes CasselsRelations.Frame
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
  (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
local notation "Sel" => ψ.dual.selmerGroup (L := Loc) τ
local notation "H₀" => right_of_real ψ τ d s
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- Represent a functional annihilating the ordinary projection
by a single value of the isogeny Cassels–Tate pairing. -/
theorem represent [Finite Sel] (i : Function.Injective (shaForm ψ τ d s))
    (f : Sel →+ F)
    (k : ∀ y : Sel, y ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range → f y = 0) :
    ∃ x : Sel, ∀ y, f y = fullTate ψ τ d H₀ x y := by
  let q := obstruction ψ τ d
  have hs := obstruction_onto ψ τ d
  let _ : Finite (ShaDefect ψ τ d) := Finite.of_surjective q hs
  have j : q.ker ≤ f.ker := fun y e => k y ((obstruction_exact ψ τ d y).mp e)
  let g := q.liftOfSurjective hs ⟨f,j⟩
  have hg (y : Sel) : g (q y) = f y :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f,j⟩ y
  obtain ⟨z,hz⟩ := BinaryCount.lift_form (A := ShaDefect ψ τ d) (defect_two ψ τ d) (shaForm ψ τ d s) i g
  obtain ⟨x,rfl⟩ := hs z
  refine ⟨x,fun y => ?_⟩
  rw [← hg,← hz]
  exact shaForm_eval ψ τ d s x y

end CharacterLift
end
end CasselsRelations.Arith
