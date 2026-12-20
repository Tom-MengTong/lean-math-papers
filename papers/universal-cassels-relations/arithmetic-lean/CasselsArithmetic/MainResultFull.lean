module

public import CasselsArithmetic.MainResultPrescription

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
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 45000

open Atlas Module LinearMap

variable (h : ListData o b g τ)
local notation "U" => I → F
local notation "A₀" => Trace.flag o b
local notation "T₀" => actual o b h.ref g τ

/-- A zero-dimensional second block can be removed, preserving
the actual coordinates on the first block. -/
theorem first_block {V : Type} [AddCommGroup V] {m : ℕ} (f : Vec m →+ V)
    (k : Vec 0 →+ V) (p : Function.Bijective (f.coprod k)) :
    Function.Bijective f := by
  constructor
  · intro x y e
    have u : f.coprod k (x,0) = f.coprod k (y,0) := by
      change f x + k 0 = f y + k 0
      rw [e]
    exact congrArg Prod.fst (p.1 u)
  intro z
  obtain ⟨⟨x,y⟩,e⟩ := p.2 z
  change f x + k y = z at e
  rw [Subsingleton.elim y 0,map_zero,add_zero] at e
  exact ⟨x,e⟩

variable (K : Flag (I → F)) (realize : Realization K (actual o b h.ref g τ))

include realize
/-- Full form prescription with all coordinates in K. When J=J₁
this realizes every linear map out of the universal relation quotient. -/
theorem full {d : ℕ} (ev : Even d) (p : Choices K d 0) :
    Set.Infinite {m | ∃ (a : Admissible o m) (f : Vec d ≃+ Pure (twist h a)),
      ∀ u x y, Atlas.phi (twist h a) u (f x) (f y) =
        (p.left u).val x y} := by
  apply (prescription h K realize p (Nat.zero_le _) ev).mono
  rintro m ⟨a,A,B,p,f,_⟩
  let q := Atlas.project (twist h a)
  have bij := first_block (q.comp A) (q.comp B) p.1
  exact ⟨a,AddEquiv.ofBijective _ bij,f⟩

end MainResult
end
end CasselsRelations.Arith
