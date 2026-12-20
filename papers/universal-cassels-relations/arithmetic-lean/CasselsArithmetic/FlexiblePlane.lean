module

public import CasselsArithmetic.AtlasKernel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas GlobalTag

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

theorem left_zero (u : U) (x : Pure t) : Atlas.phi t u 0 x = 0 :=
  add_left_cancel (show Atlas.phi t u 0 x + Atlas.phi t u 0 x = Atlas.phi t u 0 x + 0 by
    rw [← phi_left,zero_add,add_zero])

/-- An alternating binary form on a group of size four vanishes as
soon as its radical is nontrivial. This does not assume any assertion
about the parity of the dimension of a projected Selmer group. -/
theorem plane_zero (u : U) (size : Nat.card (Pure t) = 4) (v : Pure t)
    (nz : v ≠ 0) (k : ∀ x, Atlas.phi t u v x = 0) : Rel t u := by
  have : Finite (Pure t) := Nat.finite_of_card_ne_zero (by rw [size];decide)
  intro x y
  rcases binary (Atlas.phi t u x y) with e|e
  · exact e
  have d := (phi_symm t u y x).trans e
  let f : Pure t → F × F := fun z => (Atlas.phi t u z x,Atlas.phi t u z y)
  have all : Function.Surjective f := by
    rintro ⟨a,b⟩
    rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl
    · exact ⟨0,by simp only [f,left_zero]⟩
    · exact ⟨x,by simp only [f,phi_alt,e]⟩
    · exact ⟨y,by simp only [f,phi_alt,d]⟩
    exact ⟨x+y,by simp only [f,phi_left,phi_alt,e,d,zero_add,add_zero]⟩
  have inj := ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨all,by rw [size,Nat.card_prod];simp [Nat.card_eq_fintype_card,ZMod.card]⟩).injective
  exact (nz (inj (by simp only [f,k,left_zero]))).elim

end Flexible
end
end CasselsRelations.Arith
