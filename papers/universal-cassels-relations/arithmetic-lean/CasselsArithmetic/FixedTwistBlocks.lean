module

public import CasselsArithmetic.FixedTwistReciprocity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FixedTwist
open Primes CasselsRelations.Frame Blocks42
variable {I J : Type} [Fintype I] [Fintype J] {q : J → ℕ} {o : Old I}

def mark (o : Old I) (q : J → ℕ) (w : I → F) (c : F) :=
  read (barVec o q) w (eps ∘ q) c

def aggregate (q : J → ℕ) (o : Old I) (v : I → J → F)
    (w : I → F) (c : F) (x y : J → F) :=
  dot (mark o q w c) (x*y) + ∑ i, w i * outer (v i) x y

variable {x y : J → F} {m : I → F} {c S t : F}

/-- The two local sums are for the same twist and exactly the same
coefficient vector. The real contribution on x,x is t. -/
theorem kk (silent : pair (eps ∘ q) (eps ∘ q) x y = 0)
    (xy : S = aggregate q o (barVec o q) m c x y + t * dot (eps ∘ q) y)
    (xx : 0 = aggregate q o (barVec o q) m c x x + t) :
    S = ∑ i, m i * pair (barVec o q i) (barVec o q i) x y :=
  recover (v := barVec o q) (c := c) silent xy xx

theorem kh (xy : S = dot (character o q m) (x*y) +
    ∑ i, m i * (dot (barVec o q i) x * dot (vec o q i) y)) :
    S = ∑ i, m i * pair (barVec o q i) (vec o q i) x y := by
  rw [xy]
  simp only [pair,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [dot,character,barVec,Function.comp_apply,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The two local sums use the same normalized first argument.
Here t is its self-contribution at two. -/
theorem hh (a : ∀ j, Nat.Prime (q j)) (b : ∀ j, 2 < q j)
    (cop : ∀ i j, o.p i ≠ q j) (silent : pair (eps ∘ q) (eps ∘ q) x y = 0)
    (xy : S = aggregate q o (vec o q) m c x y + t * dot (eps ∘ q) y)
    (xx : 0 = aggregate q o (vec o q) m c x x + t) :
    S = ∑ i, m i * pair (vec o q i) (vec o q i) x y := by
  simp only [aggregate,mark,reverse a b cop] at xy xx
  exact recover (v := vec o q) (c := c + dot m (eps ∘ o.p)) silent xy xx

end FixedTwist
end
end CasselsRelations.Arith
