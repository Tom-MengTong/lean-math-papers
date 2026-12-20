module

public import CasselsArithmetic.MainResultBlocks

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

variable (K : Flag (I → F)) (realize : Realization K (actual o b h.ref g τ))
variable {n r : ℕ} (p : Choices K n r)

include realize
/-- Proposition 4.2 in its three subquotients. No values are
asserted for the cross block off J or the last block off J₀. -/
theorem prescription (le : r ≤ n) (ev : Even (n-r)) :
    Set.Infinite {D | ∃ a : Admissible o D, Gives K p (twist h a)} := by
  obtain ⟨X,Y,Z,pX,pY,pZ,fX,fY,fZ⟩ := p.extend
  apply (realize n r le ev X Y Z pX pY pZ).mono
  rintro D ⟨S,⟨a,t,e,A,B,k,rfl⟩,hk,hl,hm⟩
  have defn := fixed h a e
  subst t
  exact ⟨a,gives_of_entries K p _ A B k (fun u => (hk u).trans (fX u))
    (fun u => (hl u.val u.property).trans (fY u))
    (fun u => (hm u.val u.property).trans (fZ u))⟩

end MainResult
end
end CasselsRelations.Arith
