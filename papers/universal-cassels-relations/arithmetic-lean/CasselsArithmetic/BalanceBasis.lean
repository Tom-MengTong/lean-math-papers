module

public import CasselsArithmetic.AtlasKernel
public import CasselsArithmetic.BlockBasis
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Balance
open Primes CasselsRelations.Frame Blocks42
open Module
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 550000

/-- Coordinates on a finite elementary abelian group of known order. -/
theorem coord {A : Type} [AddCommGroup A] {m : ℕ}
    (two : ∀ x : A, x+x = 0) (sz : Nat.card A = 2^m) : Nonempty (Vec m ≃+ A) := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [sz];positivity)
  let _ : Module F A := AddCommGroup.zmodModule (n := 2) (by
    intro x; rw [two_smul,two])
  let v := finrank F A
  let e : Vec v ≃ₗ[F] A := LinearEquiv.ofFinrankEq _ _ (by simp [Vec,v])
  have z : v = m := Nat.pow_right_injective (by decide : 1 < (2:ℕ))
    (((card_vec v).symm.trans (Nat.card_congr e.toEquiv)).trans sz)
  rw [← z]
  exact ⟨e.toAddEquiv⟩

open Atlas
variable (t : Data o b D g τ) {m : ℕ}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2

omit [Fintype I] in
theorem any_basis (e : Nat.card (Pure t) = 2^m) :
    ∃ f : Vec m →+ S, Atlas.Basis (n:=m) (r:=0) t f 0 := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  have two (x : S) := selmer_two (τ:=τ) (V := Xcurve (b t.ref) D) (m:=2) rfl x
  have z (x : Pure t) : x+x = 0 := by
    obtain ⟨y,rfl⟩ := onto t x
    rw [← map_add,two,map_zero]
  obtain ⟨w⟩ := coord z e
  obtain ⟨f,h⟩ := lift_add two (Atlas.project t) w.toAddMonoidHom (fun x => onto t _)
  refine ⟨f,?_⟩
  let j := f.coprod (0 : Vec 0 →+ S)
  have v (x : Vec m) (y : Vec 0) : Atlas.project t (j (x,y)) = w x := by
    change Atlas.project t (f x + 0) = _
    rw [add_zero]
    exact h x
  constructor
  · rintro ⟨x,y⟩ ⟨a,b'⟩ h
    exact Prod.ext (w.injective ((v x y).symm.trans (h.trans (v a b')))) (Subsingleton.elim _ _)
  intro x
  obtain ⟨y,rfl⟩ := w.surjective x
  exact ⟨(y,0),v _ _⟩

/-- On any twist the whole relation space is the kernel of a
single linear map to strictly upper triangular entries. -/
theorem any_table (e : Nat.card (Pure t) = 2^m) :
    ∃ Z : (I → F) →ₗ[F] Blocks m 0, ∀ u, Rel t u ↔ u ∈ LinearMap.ker Z := by
  obtain ⟨f,h⟩ := any_basis t e
  exact ⟨table t f (0 : Vec 0 →+ S),fun u => (test_eq t f 0 h u).symm⟩

end Balance
end
end CasselsRelations.Arith
