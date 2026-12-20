module

public import CasselsArithmetic.FlexibleReset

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

theorem ord_inj {m : ℕ} (d : m = 2) : Function.Injective
    (toOrdinary (b := r) (D := D) τ d) := by
  subst m
  exact fun _ _ e => e

theorem killed [(Xcurve r D).IsElliptic] [(Y).IsElliptic]
    (ψ : Isogeny (Xcurve r D).toAffine (Y).toAffine) (d : ψ.degree = 2)
    (y : ψ.selmerGroup (L := Loc) τ)
    (e : mk' (line h τ) (toOrdinary τ d
      (ψ.selmerGroupToTorsion (L := Loc) τ y)) = 0) :
    y = 0 ∨ y = connecting ψ (L := Loc) τ (torsionT _ _) := by
  let f := ψ.selmerGroupToTorsion (L := Loc) τ
  let p := ψ.selmerGroupTorsionToDual (L := Loc) τ
  let T := middle ψ (L := Loc) τ d (rationalT _ _)
  have ord : toOrdinary τ d T = torsion h τ :=
    middle_two h τ d T (by rw [d];exact two_unit ℚ) rfl
  have h0 : toOrdinary τ d (f y) = 0 ∨ toOrdinary τ d (f y) = torsion h τ :=
    (eq_zero_iff _).mp e
  have u := marked_sequence ψ (L := Loc) τ d h.only_two.2 h.only_two.1
  rcases h0 with z|z
  · have j : y ∈ f.ker := AddMonoidHom.mem_ker.mpr (ord_inj (r := r) (D := D) (τ := τ) d (z.trans (map_zero (toOrdinary (b := r) (D := D) τ d)).symm))
    rw [show f.ker = _ from u.2.1] at j
    exact j
  have j : f y = T := ord_inj (r := r) (D := D) (τ := τ) d (z.trans ord.symm)
  have l : p T = 0 := (ψ.exact_selmerGroupToTorsion_selmerGroupTorsionToDual
    (L := Loc) τ T).mpr ⟨y,j⟩
  exact (u.2.2.2.1 l).elim

end Flexible
end
end CasselsRelations.Arith
