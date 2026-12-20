module

public import CasselsArithmetic.StatementBasis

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

/-- The mixed value is independent of the lift of the quotient vector. -/
theorem cross (q : restrictions t p f) (u : K.J) (x z : Vec n) (y : Vec r) :
    Φ t u.val (f (x,0)) (f (z,y)) = p.cross u x y := by
  have d : p.left u.val = 0 := mem_ker.mp (via_kills K.J p.C u.property)
  rw [show (z,y) = (z,(0:Vec r)) + (0,y) by simp,map_add,map_add,q.1,q.2.1,d]
  exact zero_add _

/-- On J₀ the form descends all the way to H, independently of both lifts. -/
theorem descends (q : restrictions t p f) (u : K.J₀) (x y : Vec r) (v w : Vec n) :
    Φ t u.val (f (v,x)) (f (w,y)) = (p.right u).val x y := by
  let u' : K.J := ⟨u.val,K.first u.property⟩
  have d : p.cross u' = 0 :=
    mem_ker.mp (via_kills (K.J₀.comap K.J.subtype) p.Ψ (show u' ∈ _ from u.property))
  have z (s t' : Vec n) (r' : Vec r) :
      Φ t u.val (f (s,0)) (f (t',r')) = 0 := by
    rw [cross t p f q u' s t' r',d]
    rfl
  rw [show (v,x) = (v,(0:Vec r)) + (0,x) by simp,map_add,
    LinearMap.map_add,LinearMap.add_apply,z,zero_add,
    show (w,y) = (w,(0:Vec r)) + (0,y) by simp,map_add,map_add,q.2.2]
  have e : Φ t u.val (f (0,x)) (f (w,0)) = Φ t u.val (f (w,0)) (f (0,x)) :=
    Atlas.phi_symm t u.val _ _
  rw [e,z,zero_add]

end Statement
end
end CasselsRelations.Arith
