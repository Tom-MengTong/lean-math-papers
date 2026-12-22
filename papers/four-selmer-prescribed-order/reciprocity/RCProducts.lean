import RCTable
import MXLocal

/-! Derive all public and private entries from the constructed form.
The input is a norm-product computation, not a hypothesis about those
entries or about their dependence on a varying prime. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Place.Recip
noncomputable section
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {P Q : Finset ℕ} {m : List ℕ}
    {ν : Bool} {d : Frame (n+1)}

variable (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
  (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m))
  (E : Computed ν l k p m d)
include z old hp hm s E

theorem Computed.split :
    SplitAtRow z.pool (fixed ν l k) (mixTable ν l k) (width l k p) p
      (affineValue l k p) m d := by
  refine ⟨?_,?_,E.cross⟩
  · intro x i hx _
    have g := sourceW z old hp hm E.aligned ν x
    have f := conicsW z old hp hm E.aligned s ν
    have H := f x
    have T := f (Pi.basisFun Bit _ i)
    have hn : (wSupport (width l k p) (affineValue l k p) m d.left x).Nonempty :=
      (physical_ne hx).image (entry m)
    rw [E.first]
    dsimp only
    rw [Urow,Vrow,←mul_add,S_shift ν s.pos,L_shift] at H T ⊢
    have eq := Source.read z.pool hm g hn H T (Or.inl rfl)
    rw [basic_W,prod_singleton] at eq
    rw [basic_W]
    exact eq
  · intro x j hx _
    have g := sourceY z old hp hm E.aligned ν x
    have f := conicsY z old hp hm E.aligned s ν
    have H := f x
    have T := f (Pi.basisFun Bit _ j)
    have hn : (ySupport (width l k p) (affineValue l k p) m d.right x).Nonempty :=
      ((physical_ne hx).mono subset_union_left).image (entry m)
    rw [E.second]
    dsimp only
    rw [Urow,Vrow,←mul_add,←neg_mul (2*(twist m:ℚ)),←neg_mul (2*(twist m:ℚ)),
      S_shift ν s.pos,R_shift] at H T ⊢
    exact Source.read z.pool hm g hn H T (Or.inr rfl)

theorem Computed.products :
    ProductsAt (Place.table z.pool (fixed ν l k)) (mixTable ν l k)
      h (width l k p) p (affineValue l k p) m d := by
  have g := Computed.split z old hp hm s E
  refine ⟨?_,?_,g.WY⟩
  · intro x i hx hi
    exact (g.W x i hx hi).trans (w_read z hp hm E.aligned _ x i hx hi).symm
  · intro x j hx hj
    refine (g.Y x j hx hj).trans (prod_congr rfl ?_)
    exact fun q hq => (y_read z hp hm E.aligned _ x j hx hq).symm

#print axioms Computed.products
end FourSelmer.Pick
