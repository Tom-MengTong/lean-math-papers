module

public import CasselsArithmetic.BlockRows
public import CasselsArithmetic.UpperEntryValues

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FixedTwist
open Primes CasselsRelations.Frame Blocks42
variable {I J : Type} [Fintype I] [Fintype J] {q : J → ℕ} {o : Old I}

def pair (u v x y : J → F) : F := dot u (x*y) + dot u x * dot v y

theorem self (u x : J → F) : pair u u x x = 0 := by
  have e : x*x = x := by ext i;exact bit_sq _
  rw [pair,e,bit_sq,twice]

def read (v : I → J → F) (b : I → F) (s : J → F) (c : F) (j : J) :=
  c * s j + ∑ i, b i * v i j

def localSum (v : I → J → F) (b : I → F) (s : J → F) (c : F) (x y : J → F) :=
  dot (read v b s c) (x*y) + ∑ i, b i * outer (v i) x y

theorem separate (v : I → J → F) (b : I → F) (s : J → F) (c : F) (x y : J → F) :
    localSum v b s c x y = c * dot s (x*y) + ∑ i, b i * pair (v i) (v i) x y := by
  simp only [localSum,outer,read,dot,add_mul,Finset.sum_mul,
    Finset.sum_add_distrib,mul_assoc,Finset.mul_sum,pair,mul_add,add_assoc]
  rw [Finset.sum_comm (f := fun i p => b p * (v p i * (x*y) i))]

/-- Only a second evaluation on the first input is needed. The last local
correction may depend on the twist, the selected rows and the first input. -/
theorem recover {v : I → J → F} {b : I → F} {s : J → F} {c : F} {x y : J → F}
    {S t : F} (silent : pair s s x y = 0)
    (xy : S = localSum v b s c x y + t * dot s y)
    (xx : 0 = localSum v b s c x x + t) :
    S = ∑ i, b i * pair (v i) (v i) x y := by
  have e : x*x = x := by ext i;exact bit_sq _
  simp only [separate,e,self,mul_zero,Finset.sum_const_zero,add_zero] at xx
  have f : t = c * dot s x := add_left_cancel (xx.symm.trans (twice _).symm)
  have d : dot s (x*y) = dot s x * dot s y :=
    add_right_cancel (silent.trans (twice _).symm)
  rw [xy,separate,d,f,mul_assoc,add_right_comm,twice,zero_add]

end FixedTwist
end
end CasselsRelations.Arith
