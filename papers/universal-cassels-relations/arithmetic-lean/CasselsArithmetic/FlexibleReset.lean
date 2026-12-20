module

public import CasselsArithmetic.FlexibleEvery
public import CasselsArithmetic.AtlasSections
public import CasselsArithmetic.AtlasPure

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

theorem inverse {m : ℕ} (e : m = 2) (x : S) :
    ∃ y, toOrdinary τ e y = x := by
  subst m
  exact ⟨x,rfl⟩

theorem middle_two (h : Good r D) (τ : Places) {m : ℕ} (e : m = 2)
    (x : (Xcurve r D).selmerGroup (L := Loc) τ m)
    (k : IsUnit (m:ℚ)) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    x.val = (Xcurve r D).kummerMap m k (rationalT _ _) →
      toOrdinary τ e x = torsion h τ := by
  subst m
  exact fun u => Subtype.ext u

/-- Modifying the projected isogeny class by the marked image of 5
can always be done upstairs without changing the pure class. -/
theorem reset [(Xcurve r D).IsElliptic] [(Y).IsElliptic]
    (ψ : Isogeny (Xcurve r D).toAffine (Y).toAffine) (d : ψ.degree = 2)
    (x : (Xcurve r D).selmerGroup (L := Loc) τ ψ.degree)
    (y : ψ.dual.selmerGroup (L := Loc) τ)
    (e : (y : Reduced ψ.dual τ h.only_two.2) =
      (ψ.selmerGroupTorsionToDual (L := Loc) τ x : Reduced ψ.dual τ h.only_two.2)) :
    ∃ z, ψ.selmerGroupTorsionToDual (L := Loc) τ z = y ∧
      (mk' (line h τ)) (toOrdinary τ d z) = (mk' (line h τ)) (toOrdinary τ d x) := by
  let F := ψ.selmerGroupTorsionToDual (L := Loc) τ
  let T := middle ψ (L := Loc) τ d (rationalT r D)
  have e' : y - F x = 0 ∨ y - F x = connecting ψ.dual (L := Loc) τ (rationalT r D) := by
    exact (QuotientAddGroup.eq_iff_sub_mem).mp e
  rcases e' with r|r
  · exact ⟨x,(sub_eq_zero.mp r).symm,rfl⟩
  have m : F T = _ := middle_image ψ (L := Loc) τ d (rationalT _ _)
  have u : toOrdinary τ d T = torsion h τ :=
    middle_two h τ d T (by rw [d];exact two_unit ℚ) rfl
  have z : (mk' (line h τ)) (torsion h τ) = 0 :=
    (eq_zero_iff _).mpr (Or.inr rfl)
  refine ⟨T+x, (map_add F _ _).trans ?_, ?_⟩
  · exact (congrArg (· + F x) (m.trans r.symm)).trans (sub_add_cancel _ _)
  rw [map_add,u,map_add,z,zero_add]

end Flexible
end
end CasselsRelations.Arith
