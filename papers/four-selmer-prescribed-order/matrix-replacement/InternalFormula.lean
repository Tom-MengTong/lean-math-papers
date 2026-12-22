import CasselsRows
/-! Derive both internal product formulas on the genuine greedy bases.
A prime in the Y target can also belong to its source. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n h p : ℕ} {l k : ℤ} {ν : Bool} {P Q : Finset ℕ} {m : List ℕ}
    {d : Frame (n+1)} {c : CrossTable} {V : Places}

theorem internal_formula (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q)
    (a : Aligned (width l k p) p (affineValue l k p) m d)
    (f : InternalRule ν l k p m d) (cross : CrossRule c l k p m d) :
    SplitAtRow z.pool (fixed ν l k) c (width l k p) p (affineValue l k p) m d := by
  refine ⟨?_,?_,cross⟩
  · intro x i hx hi
    have hi' := a.w_sub x
    have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
    have hs := supported_on (hi'.trans (filter_subset _ _))
    let I := wSupport (width l k p) (affineValue l k p) m d.left x
    let q := point (width l k p) (affineValue l k p) m (d.left i)
    have hn' : I.Nonempty := (physical_ne hx).image (entry m)
    have hq : ({q}:Finset ℕ) ⊆ m.toFinset :=
      singleton_subset_iff.mpr (List.mem_toFinset.mpr (entry_in (mem_range.mp ht.1)))
    have hI : I ⊆ Q := hs.trans (Place.from_tuple hm)
    have g : Place.Ready h I p :=
      ⟨hn',(z.pool.in_tuple hm).restrict hs,z.left hp (positive_on hi')⟩
    have sg := sign_safe z.pool hI hn' ν
    have H := f.W x i hx hi
    dsimp only at H
    rw [S_shift ν (z.positive _ hp),L_shift] at H
    have eq := Place.internal_read z.pool hm hs hq g choices
      (sg.mul (old.haveK _ hI hn')) ((sg.minus z.pool hI hn').mul (old.haveL _ hI hn'))
      (Or.inl rfl) (sign:=sgn (d.B.val (x,0) (Pi.basisFun Bit _ i,0))) (by
        rw [show modulus {q} = q by simp [modulus]]; exact H)
    rw [prod_singleton] at eq
    exact eq
  · intro x j hx hj
    have he := a.y_sub x
    have hs := supported_on ((completed_ok he).1.trans (filter_subset _ _))
    have ht := (completed_ok (a.y_sub (Pi.basisFun Bit _ j))).1
    have hd := pairwise_distinct z.pool.basic hm
    let I := ySupport (width l k p) (affineValue l k p) m d.right x
    have hn : I.Nonempty := ((physical_ne hx).mono subset_union_left).image (entry m)
    have hI : I ⊆ Q := hs.trans (Place.from_tuple hm)
    have g : Place.Ready h I (affineValue l k p) :=
      ⟨hn,(z.pool.in_tuple hm).restrict hs,
        z.right hp rfl (positive_on (completed_ok he).1) (bits_on hd he)⟩
    have sg := sign_safe z.pool hI hn ν
    have H := f.Y x j hx hj
    dsimp only at H
    rw [S_shift ν (z.positive _ hp),R_shift] at H
    exact Place.internal_read z.pool hm hs (supported_on (ht.trans (filter_subset _ _))) g choices
      (sg.mul (old.haveK _ hI hn)) sg (Or.inr rfl) H

def CasselsRows (f : Marks V ν l k (n+1) h P Q) (c : CrossTable) : Prop :=
  ∀ m p e, InternalRule ν l k p m (f m p e).frame ∧ CrossRule c l k p m (f m p e).frame

theorem CasselsRows.products {f : Marks V ν l k (n+1) h P Q} (H : CasselsRows f c)
    (z : Scope P Q l k h) (old : Place.Old Q l k) :
    SplitProducts z.pool f (fixed ν l k) c :=
  fun m p e => internal_formula z old e.2.1 e.1 (f m p e).aligned (H m p e).1 (H m p e).2

#print axioms internal_formula
#print axioms CasselsRows.products
end FourSelmer.Pick
