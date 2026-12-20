module

public import CasselsArithmetic.TwistLabel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


/-- In elementary abelian groups of order four a matching of
ordered bases determines an additive isomorphism. -/
theorem match_basis {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (m : Nat.card M = 4) (n : Nat.card N = 4)
    (u : ∀ x : M, x+x = 0) (v : ∀ x : N, x+x = 0)
    {x y : M} {a b : N} (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : x ≠ y)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : a ≠ b) :
    ∃ f : M →+ N, Function.Bijective f ∧ f x = a ∧ f y = b := by
  let f (z : M) := if z = 0 then (0:N) else if z = x then a else if z = y then b else a+b
  have z : f 0 = 0 := by simp [f]
  have l : f x = a := by simp [f,x0]
  have r : f y = b := by simp [f,y0,Ne.symm xy]
  have t : f (x+y) = a+b := by
    have h : x+y ≠ 0 := fun e => xy (add_right_cancel (e.trans (u _).symm))
    simp [f,h,x0,y0]
  have span := Twist.span_four m (u y) x0 y0 xy
  have add (i j : M) : f (i+j) = f i + f j := by
    have a1 (x y : M) : x + (x+y) = y := by rw [← add_assoc,u,zero_add]
    have b1 (x y : N) : x + (x+y) = y := by rw [← add_assoc,v,zero_add]
    have a2 : y+(x+y) = x := by rw [add_left_comm,u,add_zero]
    have b2 : b+(a+b) = a := by rw [add_left_comm,v,add_zero]
    rcases span i with hi|hi|hi|hi <;> rcases span j with hj|hj|hj|hj <;>
      rw [hi,hj] <;> simp only [zero_add,add_zero,u,v,z,l,r,t,a1,b1,a2,b2,
        add_comm y x,add_comm b a,add_comm (x+y) x,add_comm (x+y) y,
        add_comm (a+b) a,add_comm (a+b) b]
  refine ⟨AddMonoidHom.mk' f add,?_,l,r⟩
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,m.trans n.symm⟩
  intro w
  rcases Twist.span_four n (v b) a0 b0 ab w with rfl|rfl|rfl|rfl
  · exact ⟨_,z⟩
  · exact ⟨_,l⟩
  · exact ⟨_,r⟩
  · exact ⟨_,t⟩

end Signed
end
end CasselsRelations.Arith
