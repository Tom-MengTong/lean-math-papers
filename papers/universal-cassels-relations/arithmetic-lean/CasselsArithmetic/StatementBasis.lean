module

public import CasselsArithmetic.StatementForm
public import CasselsArithmetic.PaperPrescription
public import CasselsArithmetic.CoordinateAdapted

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Blocks42 Atlas Module LinearMap
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 60000

variable (t : Data o b D g τ)
local notation "U" => I → F

open MainResult
variable {n r : ℕ} {K : Flag (I → F)}
    (p : Choices K n r) (f : (Vec n × Vec r) ≃ₗ[F] V t)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2

/-- The chosen coordinates on V identify the first factor with K
and identify the second, modulo K, with H through the isogeny projection.
See Coordinate.adapted for exactness and the full radical assertion. -/
def Fits : Prop :=
  ∃ (A : Vec n →+ S) (B : Vec r →+ S), Adapted t A B ∧
    ∀ x y, forget t (f (x,y)) = Atlas.project t (A x+B y)

def restrictions : Prop :=
  (∀ (u : U) (x y : Vec n), Φ t u (f (x,0)) (f (y,0)) = (p.left u).val x y) ∧
  (∀ (u : K.J) (x : Vec n) (y : Vec r), Φ t u.val (f (x,0)) (f (0,y)) = p.cross u x y) ∧
  (∀ (u : K.J₀) (x y : Vec r), Φ t u.val (f (0,x)) (f (0,y)) = (p.right u).val x y)

/-- Turn the two sections into one linear basis. -/
theorem coordinates (w : Gives K p t) :
    ∃ g : (Vec n × Vec r) ≃ₗ[F] V t, Fits t g ∧ restrictions t p g := by
  obtain ⟨A,B,c,e,m,h⟩ := w
  let j := (Atlas.project t).comp (A.coprod B)
  let a := (forget t).symm.toAddMonoidHom.comp j
  have z : Function.Bijective a := (forget t).symm.bijective.comp c.1
  let g := LinearEquiv.ofBijective (a.toZModLinearMap 2) z
  have q (x y) : forget t (g (x,y)) = Atlas.project t (A x + B y) := rfl
  have k (x) : forget t (g (x,0)) = Atlas.project t (A x) := by rw [q,map_zero,add_zero]
  have b' (y) : forget t (g (0,y)) = Atlas.project t (B y) := by rw [q,map_zero,zero_add]
  refine ⟨g,⟨A,B,c,q⟩,fun u x y => ?_,fun u x y => ?_,fun u x y => ?_⟩
  · rw [Statement.apply,k,k,e]
  · rw [Statement.apply,k,b',m]
  · rw [Statement.apply,b',b',h]

end Statement
end
end CasselsRelations.Arith
