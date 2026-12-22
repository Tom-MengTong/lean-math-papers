import RCAxes
import RCBlocks

/-! No geometric assumptions in the construction. The entire internal
blocks, not just the surviving off-diagonal entries, are evaluated
on arbitrary masks. The rectangular table uses completed columns. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Place.Recip
noncomputable section
namespace FourSelmer.Pick
variable {n p h : ℕ} {l k : ℤ} {P Q : Finset ℕ} {m : List ℕ}
    {d : Frame (n+1)}

structure Computed (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ) (d : Frame (n+1)) : Prop where
  aligned : Aligned (width l k p) p (affineValue l k p) m d
  first : ∀ x y, d.B.val (x,0) (y,0) =
    let L := wSupport (width l k p) (affineValue l k p) m d.left
    value ((Urow ν l p m + Vrow ν l k p m)*Urow ν l p m) (L x) (L y)
  second : ∀ x y, d.B.val (0,x) (0,y) =
    let L := ySupport (width l k p) (affineValue l k p) m d.right
    value ((-(Urow ν l p m + Vrow ν l k p m))*(-Vrow ν l k p m)) (L x) (L y)
  cross : CrossRule (mixTable ν l k) l k p m d

theorem compute_at (n : ℕ) (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (ν : Bool) :
    ∃ B, Computed ν l k p m (lay (n+1) (width l k p) p (affineValue l k p) m B) := by
  let t := width l k p
  let N := affineValue l k p
  let d := lay (n+1) t p N m 0
  have al : Aligned t p N m d := laid_out _
  have a := axesW z old hp hm al s ν
  have b := axesY z old hp hm al s ν
  obtain ⟨U,u⟩ := Axis.form z.pool hm a
  obtain ⟨V,v⟩ := Axis.form z.pool hm b
  let C (i : Fin d.a) (j : Fin d.b) := mixTable ν l k m (point t N m (d.left i))
    (ySupport t N m d.right (Pi.basisFun Bit _ j)) (p % point t N m (d.left i))
  obtain ⟨B,w,y,c⟩ := complete_blocks U V C
  exact ⟨B,laid_out _,fun i j => (w i j).trans (u i j),
    fun i j => (y i j).trans (v i j),c⟩

#print axioms compute_at
end FourSelmer.Pick
