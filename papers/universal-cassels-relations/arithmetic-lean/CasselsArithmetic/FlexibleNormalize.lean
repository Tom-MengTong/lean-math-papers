module

public import CasselsArithmetic.FlexibleReset
public import CasselsArithmetic.ProjectionRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

open QuotientAddGroup
open GlobalTag Atlas
variable {τ : Places}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

include c a v s

/-- A positive primary representative, with support confined to the
split primes and satisfying the *actual* matrix test, exists on every
class, with no hypotheses on the rank of that matrix. -/
theorem normalize (x : S) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ (y : S) (w : J → F), mk' (line h τ) y = mk' (line h τ) x ∧
      Primary y.val (scalar q 0 0 w) ∧ passes D q w 0 0 := by
  dsimp only
  let _ : (Y).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  let _ : (X).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,_⟩ := h.pure (L := Loc) τ
  change Isogeny (Xcurve r D).toAffine (Y).toAffine at ψ
  have d' := ψ.degree_dual.trans d
  obtain ⟨ξ,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans d') (natCard_kummerCoeff (two_unit ℚ))
  have m := isogeny_five (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual d' h.only_two.2 i (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  obtain ⟨x',ex⟩ := inverse d x
  obtain ⟨y,ey,A,w,u,eu,ku⟩ :=
    strip_five (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
      ψ.dual τ h.only_two.2 ξ d' i m (exhausted h c a v s).2
      (ψ.selmerGroupTorsionToDual (L := Loc) τ x')
  have f := (selmer_places (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual d' h.only_two.2 i τ eu (c := y.val) ku).mp y.property
  obtain ⟨rfl,pass⟩ := (local_iff h c a v s w A).1.mp f
  obtain ⟨z,ez,zx⟩ := reset h ψ d x' y ey
  refine ⟨toOrdinary τ d z,w,zx.trans (congrArg _ ex),⟨u,eu,?_⟩,pass⟩
  erw [toOrdinary_apply (b := r) d z]
  exact (toTwo_read d z).trans ((projection_read h ψ τ d ξ i z).symm.trans
    ((congrArg (readSel (V := Y) (a := -2*coeffA r D) (b := coeffT r D) ψ.dual τ ξ) ez).trans ku))

end Flexible
end
end CasselsRelations.Arith
