module

public import CasselsArithmetic.AtlasPure

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

open QuotientAddGroup
local notation "G₀" => t.good t.ref
local notation "M" => line (t.good t.ref) τ

omit [Fintype I] in
theorem symmetric (i : I) (x y : S) : native t i x y = native t i y x := by
  have d := diag t i (x+y)
  rw [left,right,right,diag,diag,zero_add,add_zero] at d
  exact add_right_cancel (d.trans (twice _).symm)

omit [Fintype I] in
theorem left_eq (i : I) {x x' : S} (e : project t x = project t x') (y : S) :
    native t i x y = native t i x' y := by
  have j : x - x' ∈ M := by
    rw [sub_eq_add_neg,add_comm]
    exact QuotientAddGroup.eq.mp e.symm
  have b : native t i (x-x') y = 0 := by
    rcases j with d|d
    · rw [d]
      exact add_right_cancel ((left t i 0 0 y).symm.trans
        (by rw [zero_add,zero_add]))
    rw [d]
    exact ann t i y
  calc
    _ = native t i (x-x'+x') y := by rw [sub_add_cancel]
    _ = _ := by rw [left,b,zero_add]

omit [Fintype I] in
theorem congr (i : I) {x y x' y' : S}
    (e : project t x = project t x') (h : project t y = project t y') :
    native t i x y = native t i x' y' := by
  rw [left_eq t i e,symmetric t i x',left_eq t i h,symmetric]

/-- The sum of the actual first pairings on the pure ordinary Selmer group. -/
def phi (u : U) (x y : Pure t) : F :=
  atPair t ((onto t x).choose) ((onto t y).choose) u

theorem pull (u : U) (x y : S) :
    phi t u (project t x) (project t y) = atPair t x y u := by
  rw [phi,atPair_apply,atPair_apply]
  exact Finset.sum_congr rfl fun j _ => congr t _ (onto t _).choose_spec (onto t _).choose_spec

theorem phi_left (u : U) (x y z : Pure t) :
    phi t u (x+y) z = phi t u x z + phi t u y z := by
  obtain ⟨x,rfl⟩ := onto t x
  obtain ⟨y,rfl⟩ := onto t y
  obtain ⟨z,rfl⟩ := onto t z
  simp only [← map_add (project t),pull,atPair_apply,left,Finset.sum_add_distrib]

theorem phi_right (u : U) (x y z : Pure t) :
    phi t u z (x+y) = phi t u z x + phi t u z y := by
  obtain ⟨x,rfl⟩ := onto t x
  obtain ⟨y,rfl⟩ := onto t y
  obtain ⟨z,rfl⟩ := onto t z
  simp only [← map_add (project t),pull,atPair_apply,right,Finset.sum_add_distrib]

theorem phi_alt (u : U) (x : Pure t) : phi t u x x = 0 := by
  obtain ⟨x,rfl⟩ := onto t x
  simp only [pull,atPair_apply,diag,Finset.sum_const_zero]

theorem phi_symm (u : U) (x y : Pure t) : phi t u x y = phi t u y x := by
  have d := phi_alt t u (x+y)
  rw [phi_left,phi_right,phi_right,phi_alt,phi_alt,zero_add,add_zero] at d
  exact add_right_cancel (d.trans (twice _).symm)

end Atlas
end
end CasselsRelations.Arith
