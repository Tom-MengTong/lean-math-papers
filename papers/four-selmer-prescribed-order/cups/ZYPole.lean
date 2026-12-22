import ZYRoot
import ZXView

/-! A unit coordinate puts the cocycle on a particular two-torsion
axis. The value at another root determines its quadratic character. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith Polynomial
namespace FourSelmer.Bridge
open Mixed
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {e i j : ℚ}
    {f : ℚ[X]} {u : W.toAffine.Aˣ} {b : ℕ}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "C" => SeparableClosure ℚ
local notation "r" => algebraMap ℚ C

abbrev Frame.pole (E : Frame W e i j) := W.twoTorsionCoeff E.roots.base E.dy

theorem Frame.view (E : Frame W e i j) :
    View E.pole E.flip.pole E.last.pole (r e) (r i) (r j) :=
  ⟨E.face,E.flip.face,E.last.face,(E.overField C).roots⟩

theorem select_axis {T U : W.TorsionCoeff 2} (h : T ≠ 0) (l : U ≠ 0) (t : T ≠ U)
    {x : W.TorsionCoeff 2} (z : test h x = 0) :
    x = select T (test l x) := by
  rcases (test_ker h x).mp z with rfl|rfl
  · rw [map_zero,select,ite_eq_left rfl]
  rw [test_ne l h t,select,ite_eq_right one_ne_zero]

variable [W.toAffine.IsCharNeTwoNF]
theorem Frame.onAxis (E : Frame W e i j) (x : Z1 G (W.TorsionCoeff 2))
    (k : (u:W.toAffine.M) = TwoDescent.cohomologicalMap W (two_unit ℚ)
      (Multiplicative.ofAdd (H1pi _ _ x)))
    (w : (u:W.toAffine.A) = AdjoinRoot.mk W.toAffine.f f)
    (l : f.eval e = 1) (m : f.eval j = b) (d : b ≠ 0) :
    OnAxis x E.pole b := by
  intro g
  have s := root_test (a:=1) E.roots.base E.dy x k w l g
  rw [Units.val_one,map_one] at s
  have z := s.unique (j:=0) ⟨1,by simp,by simp [eps_zero]⟩ one_ne_zero
  have y := root_test (a:=Units.mk0 (b:ℚ) (Nat.cast_ne_zero.mpr d))
    E.last.roots.base E.last.dy x k w m g
  rw [Units.val_mk0,map_natCast] at y
  exact ⟨_,y,select_axis E.face.nz E.last.face.nz
    (E.face.ne E.last.face E.view.roots.je.symm) z⟩

#print axioms Frame.view
#print axioms Frame.onAxis
end FourSelmer.Bridge
