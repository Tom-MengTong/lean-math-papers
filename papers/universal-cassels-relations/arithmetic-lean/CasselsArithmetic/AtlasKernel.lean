module

public import CasselsArithmetic.AtlasBasis
public import CasselsArithmetic.AtlasPhi
public import CasselsArithmetic.AtlasSpan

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

variable {n r : ℕ}
  (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)

open QuotientAddGroup LinearMap

def Rel (u : U) : Prop := ∀ x y, phi t u x y = 0

theorem Rel.iff (u : U) : Rel t u ↔ ∀ x y, atPair t x y u = 0 := by
  constructor
  · intro h x y
    rw [← pull]
    exact h _ _
  intro h x y
  obtain ⟨x,rfl⟩ := onto t x
  obtain ⟨y,rfl⟩ := onto t y
  rw [pull,h]

theorem test_eq (e : Basis t A B) (u : U) :
    table t A B u = 0 ↔ Rel t u := by
  constructor
  · intro k
    let L := (project t).comp A
    let H := (project t).comp B
    refine extend_blocks (phi t u) L H (phi_left t u) (phi_symm t u) e.2 ?_ ?_ ?_
    · refine extend_upper (phi t u) L (phi_left t u) (phi_symm t u) (phi_alt t u) ?_
      intro j i
      change phi t u (project t _) (project t _) = _
      rw [pull,← top t A B,k]
      rfl
    · refine extend_rectangle (phi t u) L H (phi_left t u) (phi_right t u) ?_
      intro i j
      change phi t u (project t _) (project t _) = _
      rw [pull,← across t A B,k]
      rfl
    · refine extend_upper (phi t u) H (phi_left t u) (phi_symm t u) (phi_alt t u) ?_
      intro j i
      change phi t u (project t _) (project t _) = _
      rw [pull,← bottom t A B,k]
      rfl
  intro h
  have z := (Rel.iff t u).mp h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext ⟨j,i⟩
    exact z _ _
  · funext ⟨i,j⟩
    exact z _ _
  · funext ⟨j,i⟩
    exact z _ _

end Atlas
end
end CasselsRelations.Arith
