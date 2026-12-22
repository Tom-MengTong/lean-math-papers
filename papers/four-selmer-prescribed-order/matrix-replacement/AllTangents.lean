import MixedRead
import InternalFormula

/-! One tangent input for each type of entry in the marked matrix.
The mixed table, the fixed signs and the moving Hilbert products
are constructed, not assumed. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p : ℕ} {l k : ℤ} {ν : Bool} {P Q : Finset ℕ} {m : List ℕ}
    {d : Frame (n+1)} {V : Places}

def MixedRule (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ) (d : Frame (n+1)) : Prop :=
  ∀ (i : Fin d.a) (j : Fin d.b),
    let t := width l k p
    let U := affineValue l k p
    pairMixed ν l k p m (point t U m (d.left i))
      (ySupport t U m d.right (Pi.basisFun Bit _ j))
      (d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j))

theorem mixed_formula (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q)
    (a : Aligned (width l k p) p (affineValue l k p) m d)
    (H : MixedRule ν l k p m d) :
    CrossRule (mixTable ν l k) l k p m d := by
  intro i j
  have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
  have he := a.y_sub (Pi.basisFun Bit _ j)
  have hs := supported_on ((completed_ok he).1.trans (filter_subset _ _))
  have hd := pairwise_distinct z.pool.basic hm
  exact mixed_read z old hm (List.mem_toFinset.mpr (entry_in (mem_range.mp ht.1))) hp
    ht.2 hs (z.right hp rfl (positive_on (completed_ok he).1) (bits_on hd he)) (H i j)

def TangentRows (f : Marks V ν l k (n+1) h P Q) : Prop :=
  ∀ m p e, InternalRule ν l k p m (f m p e).frame ∧ MixedRule ν l k p m (f m p e).frame

theorem TangentRows.cassels {f : Marks V ν l k (n+1) h P Q} (H : TangentRows f)
    (z : Scope P Q l k h) (old : Place.Old Q l k) : CasselsRows f (mixTable ν l k) :=
  fun m p e => ⟨(H m p e).1,mixed_formula z old e.2.1 e.1 (f m p e).aligned (H m p e).2⟩

#print axioms mixed_formula
#print axioms TangentRows.cassels
end FourSelmer.Pick
