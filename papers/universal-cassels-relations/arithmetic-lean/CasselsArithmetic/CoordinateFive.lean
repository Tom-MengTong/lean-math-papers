module

public import CasselsArithmetic.FlexibleNormalize
public import CasselsArithmetic.FlexibleGraph

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Coordinate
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

theorem marked (h : Good r D) (τ : Places) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ u : ℚˣ, (u:ℚ) = 5 ∧ tests (markedTest r D) (torsion h τ).val = value u := by
  dsimp only
  let _ : (Y).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  let _ : (X).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,_⟩ := h.pure (L := Loc) τ
  change Isogeny (Xcurve r D).toAffine (Y).toAffine at ψ
  have d' := ψ.degree_dual.trans d
  obtain ⟨ξ,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans d') (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨u,m,_,t⟩ := isogeny_five (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual d' h.only_two.2 i (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  let y := middle ψ (L := Loc) τ d (rationalT r D)
  have z : toOrdinary τ d y = torsion h τ :=
    Flexible.middle_two h τ d y (by rw [d];exact two_unit ℚ) rfl
  refine ⟨u,m,?_⟩
  erw [← z,toOrdinary_apply (b := r) d y]
  have p := middle_image ψ (L := Loc) τ d (rationalT r D)
  exact (toTwo_read d y).trans ((projection_read h ψ τ d ξ i y).symm.trans
    ((congrArg (readSel (V := Y) (a := -2*coeffA r D) (b := coeffT r D) ψ.dual τ ξ) p).trans t))

end Coordinate
end
end CasselsRelations.Arith
