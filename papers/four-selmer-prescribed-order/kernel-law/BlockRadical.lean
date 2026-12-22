import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap

/-! Section 8 after a complement to the radical has been chosen.
H is the target of Q (the dual of the old radical). The equations are
written with signs so that the statement holds over an arbitrary field. -/
open Module LinearMap
noncomputable section
namespace FourSelmer.Reduction
variable {F X Y H : Type} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup H] [Module F H]
variable (N : X ≃ₗ[F] Dual F X) (Q : Y →ₗ[F] H) (R : Y →ₗ[F] Dual F X)
    (V : Y →ₗ[F] Dual F Y)

def correction : Y →ₗ[F] Dual F Y :=
  R.flip.comp (N.symm.toLinearMap.comp R)

lemma correction_alt (ha : ∀ x, N x x = 0) (y : Y) : correction N R y y = 0 := by
  change R y (N.symm (R y)) = 0
  simpa using ha (N.symm (R y))

def cut (W : Y →ₗ[F] Dual F Y) : ker Q →ₗ[F] Dual F (ker Q) :=
  (ker Q).subtype.dualMap.comp (W.comp (ker Q).subtype)

abbrev solutions := {u : Dual F H × X × Y //
    Q u.2.2 = 0 ∧ N u.2.1 = R u.2.2 ∧
    Q.dualMap u.1 = V u.2.2 + R.flip u.2.1}

def project (u : solutions N Q R V) :
    ker (cut Q (V + correction N R)) := by
  refine ⟨⟨u.val.2.2, u.property.1⟩, ?_⟩
  rw [mem_ker]
  ext z
  change (V u.val.2.2 + R.flip (N.symm (R u.val.2.2))) z.val = 0
  rw [← u.property.2.1, N.symm_apply_apply, ← u.property.2.2]
  change u.val.1 (Q z.val) = 0
  rw [show Q z.val = 0 from z.property, map_zero]

theorem radical_bijective (hq : Function.Surjective Q) :
    Function.Bijective (project N Q R V) := by
  constructor
  · rintro ⟨⟨s,x,y⟩, _, hx, hs⟩ ⟨⟨t,w,z⟩, _, hw, ht⟩ h
    have e : y = z := congrArg (fun u => u.val.val) h
    change N x = R y at hx
    change N w = R z at hw
    change Q.dualMap s = V y + R.flip x at hs
    change Q.dualMap t = V z + R.flip w at ht
    subst z
    have ex := N.injective (hx.trans hw.symm)
    subst w
    have es := dualMap_injective_of_surjective hq (hs.trans ht.symm)
    subst t
    rfl
  · rintro ⟨y, hy⟩
    rw [mem_ker] at hy
    have hm : (V + correction N R) y.val ∈ range Q.dualMap := by
      rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro z hz
      exact DFunLike.congr_fun hy (⟨z,hz⟩ : ker Q)
    obtain ⟨s, hs⟩ := hm
    exact ⟨⟨(s, N.symm (R y.val), y.val), y.property, N.apply_symm_apply _, hs⟩, rfl⟩

#print axioms correction_alt
#print axioms radical_bijective
end FourSelmer.Reduction
