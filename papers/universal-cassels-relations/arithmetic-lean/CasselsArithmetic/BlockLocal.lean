module

public import CasselsArithmetic.BlockDiagonal

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

variable {I J : Type} [Fintype I] [Fintype J]

/-- Components in the marked basis T,P. -/
structure Label (J I : Type) where
  primary : J → F
  tame : J → F
  old : I → F

/-- Three old smooth directions T, P, T+P, in this order. -/
def old (w b c z a z' a' : F) : F :=
  w * a * a' + b * z * z' + c * (z+a) * (z'+a')

/-- e(Bw,w') at a split moving place. -/
def moving (d l e d' x y x' y' : F) : F :=
  (d*x + l*y)*y' + (e*x + d'*y)*x'

def v (o : Old I) (p : I) (l : ℕ) := nb (o.p p) l
def bar (o : Old I) (p : I) (l : ℕ) := nb l (o.p p)

def kernel (o : Old I) (q : J → ℕ) (x : J → F) : Label J I :=
  ⟨0,x,fun p => dot (bar o p ∘ q) x⟩

def total (o : Old I) (q : J → ℕ) (w b c : I → F)
    (d l e d' : J → F) (x y : Label J I) : F :=
  (∑ j, moving (d j) (l j) (e j) (d' j) (x.tame j) (x.primary j)
    (y.tame j) (y.primary j)) +
  ∑ p, old (w p) (b p) (c p) (x.old p) (dot (v o p ∘ q) x.primary)
    (y.old p) (dot (v o p ∘ q) y.primary)

theorem KK_local (o : Old I) (q : J → ℕ) (w b c : I → F)
    (d l d' : J → F) (e : ℕ → F) (t : F) (x y : J → F) :
    total o q w b c d l (e ∘ q) d' (kernel o q x) (kernel o q y) +
      t * outer (eps ∘ q) x y = raw (bar o) (b+c) e t q x y := by
  rw [total,raw,add_right_comm]
  congr 2
  · simp [kernel,moving,dot,mul_assoc]
  · funext p
    simp [kernel,old,outer,dot,add_mul,mul_assoc]

def character (o : Old I) (q : J → ℕ) (b : I → F) (j : J) :=
  ∑ p, b p * bar o p (q j)

theorem KH_local (o : Old I) (q : J → ℕ) (w b : I → F)
    (l : J → F) (t : F) (x : J → F) (y : Label J I) :
    total o q w b b (character o q b) l 0 (character o q b) (kernel o q x) y +
      t * outer (eps ∘ q) (kernel o q x).primary y.primary =
      dot (character o q b) (x*y.primary) +
      ∑ p, b p * (dot (bar o p ∘ q) x * dot (v o p ∘ q) y.primary) := by
  rw [show t * outer (eps ∘ q) (kernel o q x).primary y.primary = 0 by
    simp [outer,kernel,dot],add_zero,total]
  congr 1
  · simp [moving,kernel,dot,mul_assoc]
  · apply Finset.sum_congr rfl
    intro p _
    have z (r : J → F) : dot r 0 = 0 := by simp [dot]
    simp only [old,kernel,z,mul_zero,zero_mul,zero_add,add_zero,mul_add,
      ← add_assoc,twice,mul_assoc]

theorem HH_local (o : Old I) (q : J → ℕ) (w : I → F)
    (l : ℕ → F) (t : F) (x y : Label J I) :
    total o q w 0 0 (character o q 0) (l ∘ q) 0 (character o q 0) x y +
      t * outer (eps ∘ q) x.primary y.primary =
      raw (v o) w l t q x.primary y.primary := by
  rw [total,raw,add_right_comm]
  simp [character,moving,old,dot,outer,mul_assoc]

end Blocks42
end
end CasselsRelations.Arith
