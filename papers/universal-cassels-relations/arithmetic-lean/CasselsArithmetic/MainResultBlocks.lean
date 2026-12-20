module

public import CasselsArithmetic.MainResultWitness
public import CasselsArithmetic.MainResultChoices

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 320000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 40000

open Atlas Module LinearMap

variable (h : ListData o b g τ)
local notation "U" => I → F
local notation "A₀" => Trace.flag o b
local notation "T₀" => actual o b h.ref g τ

variable (K : Flag (I → F))
variable {n r : ℕ} (p : Choices K n r)

/-- The three assertions in Proposition 4.2, stated on quotient
arguments and evaluated on every pair of vectors. -/
def Gives (t : Data o b D g τ) : Prop :=
  ∃ (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
    (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2),
    Adapted t A B ∧
    (∀ (u : I → F) (x y : Vec n), Atlas.phi t u (Atlas.project t (A x)) (Atlas.project t (A y)) =
      (p.left u).val x y) ∧
    (∀ (u : K.J) (x : Vec n) (y : Vec r), Atlas.phi t u.val (Atlas.project t (A x)) (Atlas.project t (B y)) =
      p.cross u x y) ∧
    (∀ (u : K.J₀) (x y : Vec r), Atlas.phi t u.val (Atlas.project t (B x)) (Atlas.project t (B y)) =
      (p.right u).val x y)

theorem gives_of_entries (t : Data o b D g τ)
    (A : Vec n →+ (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ 2)
    (B : Vec r →+ (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ 2)
    (k : Adapted t A B)
    (top : ∀ u, (table t A B u).1 = entry n (p.left u))
    (mid : ∀ u : K.J, (table t A B u.val).2.1 = rectangle n r (p.cross u))
    (btm : ∀ u : K.J₀, (table t A B u.val).2.2 = entry r (p.right u)) :
    Gives K p t := by
  let L := (Atlas.project t).comp A
  let H := (Atlas.project t).comp B
  refine ⟨A,B,k,fun u => ?_,fun u => ?_,fun u => ?_⟩
  · refine from_upper (Atlas.phi t u) (phi_left t u) (phi_symm t u)
      (phi_alt t u) L (p.left u) ?_
    intro j i
    change Atlas.phi t u (Atlas.project t _) (Atlas.project t _) = _
    rw [pull,← Atlas.top t A B]
    exact congrFun (top u) ⟨j,i⟩
  · refine from_rectangle (Atlas.phi t u.val) (phi_left t _) (phi_symm t _) L H (p.cross u) ?_
    intro i j
    change Atlas.phi t u.val (Atlas.project t _) (Atlas.project t _) = _
    rw [pull,← Atlas.across t A B]
    exact congrFun (mid u) (i,j)
  · refine from_upper (Atlas.phi t u.val) (phi_left t _) (phi_symm t _) (phi_alt t _) H (p.right u) ?_
    intro j i
    change Atlas.phi t u.val (Atlas.project t _) (Atlas.project t _) = _
    rw [pull,← Atlas.bottom t A B]
    exact congrFun (btm u) ⟨j,i⟩

end MainResult
end
end CasselsRelations.Arith
