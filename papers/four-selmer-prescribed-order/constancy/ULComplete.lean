import ULRowScale
import ULTable
import EVRows

/-! Complete tangent rules on the actual divisor chart. Each
source point is arbitrary, as are the proper local points. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Place FourSelmer.Place.Recip FourSelmer.Place.Constancy FourSelmer.Place.Cover
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} [(model ν l k p (twist m)).IsElliptic]

variable (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
  (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (D : LinkedRow l k p m)
  (a : Aligned (width l k p) p (affineValue l k p) m d) (f : Atlas τ σ ν l k p m d)
include z old hp hm s D a f

theorem Atlas.first_rule (x y : Bits (Fin d.a)) :
    let L := wSupport (width l k p) (affineValue l k p) m d.left
    let U := Urow ν l p m
    let V := Vrow ν l k p m
    PairRule (modulus (L x)) (modulus (L y)) (U+V) U
      (sgn (value ((U+V)*U) (L x) (L y))) := by
  intro L U V i j hi hj
  have C := conicsW z old hp hm a s ν
  refine all_internal z.pool hm (C x) (C y) (D.axis z.pool hm s a ν y 0).1 hi hj ?_
  intro q _
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  have X := f.W x
  obtain ⟨w⟩ := X.local_all q hd hl hr (s.sum ν)
  simp only [Rat.cast_natCast,Rat.cast_one] at w
  exact ready_W w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hr) hi hj

theorem Atlas.second_rule (x y : Bits (Fin d.b)) :
    let L := ySupport (width l k p) (affineValue l k p) m d.right
    let U := Urow ν l p m
    let V := Vrow ν l k p m
    PairRule (modulus (L x)) (modulus (L y)) (-(U+V)) (-V)
      (sgn (value ((-(U+V))*(-V)) (L x) (L y))) := by
  intro L U V i j hi hj
  have C := conicsY z old hp hm a s ν
  refine all_internal z.pool hm (C x) (C y) (D.axis z.pool hm s a ν 0 y).2.minus hi hj ?_
  intro q _
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  have X := f.Y x
  obtain ⟨w⟩ := X.local_all q hd hl hr (s.sum ν)
  simp only [Rat.cast_natCast,Rat.cast_one] at w
  exact ready_Y w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hl) hi hj

set_option maxHeartbeats 730000 in
theorem Atlas.cross_rule (i : Fin d.a) (j : Fin d.b) :
    let q := point (width l k p) (affineValue l k p) m (d.left i)
    let J := ySupport (width l k p) (affineValue l k p) m d.right (Pi.basisFun Bit _ j)
    pairMixed ν l k p m q J (mixTable ν l k m q J (p%q)) := by
  intro q J
  have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
  have he := a.y_sub (Pi.basisFun Bit _ j)
  have hj := pairwise_distinct z.pool.basic hm
  have hy := z.right hp rfl (positive_on (completed_ok he).1) (bits_on hj he)
  have ha := List.mem_toFinset.mpr (entry_in (mem_range.mp ht.1))
  refine entire_table z old hm ha hp ht.2 hy (conicsY z old hp hm a s ν _)
    (D.axis z.pool hm s a ν 0 (Pi.basisFun Bit _ j)).2 ?_
  intro e h r _
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  have X := f.basis i
  obtain ⟨w⟩ := X.local_all r hd hl hr (s.sum ν)
  simp only [Rat.cast_natCast,Rat.cast_one] at w
  exact ready_mixed w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hr) h

#print axioms Atlas.first_rule
#print axioms Atlas.second_rule
#print axioms Atlas.cross_rule
end FourSelmer.Pick
