import BlockValues

/-! The matrix hypotheses now use T_A(U;q) itself, with a single norm
solution per source/norm pair, plus two fixed signs. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n t h U p : ℕ} {l k : ℤ} {V : Places} {ν : Bool} {P Q : Finset ℕ}
    {m : List ℕ} {s : Place.Fixed} {c : CrossTable}

structure SplitAtRow (H : Pool8 h Q) (s : Place.Fixed) (c : CrossTable) (t p U : ℕ)
    (m : List ℕ) (d : Frame (n+1)) : Prop where
  W : ∀ (x : Bits (Fin d.a)) (i : Fin d.a), x ≠ 0 → x i = 0 →
    let I := wSupport t U m d.left x
    let q := point t U m (d.left i)
    sgn (d.B.val (x,0) (Pi.basisFun Bit _ i,0)) =
      Place.moving H s.branch I p q * sgn (s.w I q)
  Y : ∀ (x : Bits (Fin d.b)) (j : Fin d.b), x ≠ 0 → x j = 0 →
    let I := ySupport t U m d.right x
    sgn (d.B.val (0,x) (0,Pi.basisFun Bit _ j)) =
      ∏ q ∈ ySupport t U m d.right (Pi.basisFun Bit _ j),
        Place.moving H s.branch I U q * sgn (s.y I q)
  WY : ∀ (i : Fin d.a) (j : Fin d.b),
    d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j) =
      c m (point t U m (d.left i)) (ySupport t U m d.right (Pi.basisFun Bit _ j))
        (p % point t U m (d.left i))

def SplitProducts (H : Pool8 h Q) (f : Marks V ν l k (n+1) h P Q)
    (s : Place.Fixed) (c : CrossTable) : Prop :=
  ∀ m p e, SplitAtRow H s c (width l k p) p (affineValue l k p) m (f m p e).frame

theorem SplitProducts.products {H : Pool8 h Q} {f : Marks V ν l k (n+1) h P Q}
    (g : SplitProducts H f s c) (z : Scope P Q l k h) :
    LocalProducts f (Place.table H s) c := by
  intro m p e
  have a := (f m p e).aligned
  refine ⟨?_,?_,(g m p e).WY⟩
  · intro x i hx hi
    exact ((g m p e).W x i hx hi).trans (w_read z e.2.1 e.1 a s x i hx hi).symm
  · intro x j hx hj
    refine ((g m p e).Y x j hx hj).trans (prod_congr rfl ?_)
    exact fun q hq => (y_read z e.2.1 e.1 a s x j hx hq).symm

#print axioms SplitProducts.products
end
end FourSelmer.Pick
