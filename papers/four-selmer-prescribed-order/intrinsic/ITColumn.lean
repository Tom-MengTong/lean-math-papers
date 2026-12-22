import ITSum
import ULFinal

/-! The source of a mixed entry can be any W prime. The target can be
any admissible Y divisor, independently of the ordering of the primes. -/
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

set_option maxHeartbeats 730000 in
theorem Atlas.column_rule (i : Fin d.a) (y : Bits (Fin d.b)) :
    let q := point (width l k p) (affineValue l k p) m (d.left i)
    let J := ySupport (width l k p) (affineValue l k p) m d.right y
    pairMixed ν l k p m q J (mixTable ν l k m q J (p%q)) := by
  intro q J
  have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
  have he := a.y_sub y
  have hj := pairwise_distinct z.pool.basic hm
  have hy := z.right hp rfl (positive_on (completed_ok he).1) (bits_on hj he)
  have ha := List.mem_toFinset.mpr (entry_in (mem_range.mp ht.1))
  refine entire_table z old hm ha hp ht.2 hy (conicsY z old hp hm a s ν _)
    (D.axis z.pool hm s a ν 0 y).2 ?_
  intro e h r _
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  have X := f.basis i
  obtain ⟨w⟩ := X.local_all r hd hl hr (s.sum ν)
  simp only [Rat.cast_natCast,Rat.cast_one] at w
  exact ready_mixed w X.index (mul_ne_zero (mul_ne_zero (by norm_num) hd) hr) h

set_option maxHeartbeats 760000 in
omit D a in
theorem Computed.observe_column (E : Computed ν l k p m d) (i : Fin d.a) (y : Bits (Fin d.b)) :
    TestedWY (wAddress l k p m d (Pi.basisFun Bit _ i))
    (yAddress l k p m d y) (Urow ν l p m) (Vrow ν l k p m)
    (d.B.val (Pi.basisFun Bit _ i,0) (0,y)) := by
  have a := E.aligned
  have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
  have he := a.y_sub y
  have hs := supported_on ((completed_ok he).1.trans (filter_subset _ _))
  have hj := pairwise_distinct z.pool.basic hm
  have hy := z.right hp rfl (positive_on (completed_ok he).1) (bits_on hj he)
  have ha := List.mem_toFinset.mpr (entry_in (mem_range.mp ht.1))
  let _ : Fact (Nat.Prime (entry m (atIndex (n+1) (piv (width l k p) (affineValue l k p) m) (d.left i)))) :=
    ⟨(z.pool.in_tuple hm _ ha).1⟩
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  obtain ⟨safe,_⟩ := both_safe z old hm ha hp ht.2 ν
  have ee := (scaled_local z.pool hm ha safe).1
  rw [wAddress_basis,E.column hj i y]
  refine tested_cross (τ:=τ) (σ:=σ) (d:=(twist m:ℚ))
    (P:=leftShift ν l p) (M:=rightShift ν l k p) hd hl hr (s.sum ν)
    (f.basis i) (splitBase ν k m _) ?_ (mixed_eval z old hm ha hp ht.2 hs hy ν)
  rw [←mul_add,S_shift ν s.pos]
  exact ee

#print axioms Atlas.column_rule
#print axioms Computed.observe_column
end FourSelmer.Pick
