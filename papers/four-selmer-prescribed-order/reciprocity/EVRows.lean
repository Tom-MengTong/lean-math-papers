import EVChart

/-! On an actual Selmer chart every observed bit is the product of
two nonvanishing tangent evaluations at a common local point per prime.
There is no local sign law assumed here. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)}

structure TangentRow (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p : ℕ)
    (m : List ℕ) (d : Frame (n+1)) [(model ν l k p (twist m)).IsElliptic] : Prop where
  layout : Aligned (width l k p) p (affineValue l k p) m d
  atlas : Nonempty (Atlas τ σ ν l k p m d)
  first : ∀ x y, TestedW (wAddress l k p m d x) (wAddress l k p m d y)
    (Urow ν l p m) (Vrow ν l k p m) (d.B.val (x,0) (y,0))
  second : ∀ x y, TestedY (yAddress l k p m d x) (yAddress l k p m d y)
    (Urow ν l p m) (Vrow ν l k p m) (d.B.val (0,x) (0,y))
  rect : ∀ i j, TestedWY (wAddress l k p m d (Pi.basisFun Bit _ i))
    (yAddress l k p m d (Pi.basisFun Bit _ j)) (Urow ν l p m) (Vrow ν l k p m)
    (d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j))

variable [(model ν l k p (twist m)).IsElliptic] (z : Scope P Q l k h) (old : Place.Old Q l k)
  (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m))
  (E : Computed ν l k p m d) (f : Atlas τ σ ν l k p m d)
include z old hp hm s E f

set_option maxHeartbeats 760000 in
theorem Computed.test_cross (i : Fin d.a) (j : Fin d.b) :
    TestedWY (wAddress l k p m d (Pi.basisFun Bit _ i))
    (yAddress l k p m d (Pi.basisFun Bit _ j)) (Urow ν l p m) (Vrow ν l k p m)
    (d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j)) := by
  have a := E.aligned
  have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
  have he := a.y_sub (Pi.basisFun Bit _ j)
  have hs := supported_on ((completed_ok he).1.trans (filter_subset _ _))
  have hj := pairwise_distinct z.pool.basic hm
  have hy := z.right hp rfl (positive_on (completed_ok he).1) (bits_on hj he)
  have ha := List.mem_toFinset.mpr (entry_in (mem_range.mp ht.1))
  let _ : Fact (Nat.Prime (entry m (atIndex (n+1) (piv (width l k p) (affineValue l k p) m) (d.left i)))) :=
    ⟨(z.pool.in_tuple hm _ ha).1⟩
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  obtain ⟨safe,_⟩ := both_safe z old hm ha hp ht.2 ν
  have ee := (scaled_local z.pool hm ha safe).1
  rw [wAddress_basis,E.cross i j]
  refine tested_cross (τ:=τ) (σ:=σ) (d:=(twist m:ℚ))
    (P:=leftShift ν l p) (M:=rightShift ν l k p) hd hl hr (s.sum ν)
    (f.basis i) (splitBase ν k m _) ?_ (mixed_eval z old hm ha hp ht.2 hs hy ν)
  rw [←mul_add,S_shift ν s.pos]
  exact ee

set_option maxHeartbeats 760000 in
theorem Computed.realize : TangentRow τ σ ν l k p m d := by
  obtain ⟨hd,hl,hr⟩ := s.shifts ν
  refine ⟨E.aligned,⟨f⟩,?_,?_,Computed.test_cross z old hp hm s E f⟩
  · intro x y
    rw [E.first]
    have a := conicsW z old hp hm E.aligned s ν
    exact tested_first (τ:=τ) (σ:=σ) (d:=(twist m:ℚ))
      (P:=leftShift ν l p) (M:=rightShift ν l k p) hd hl hr (s.sum ν)
      z.pool hm (f.W x) (a x) (a y)
  · intro x y
    rw [E.second]
    have a := conicsY z old hp hm E.aligned s ν
    exact tested_second (τ:=τ) (σ:=σ) (d:=(twist m:ℚ))
      (P:=leftShift ν l p) (M:=rightShift ν l k p) hd hl hr (s.sum ν)
      z.pool hm (f.Y x) (a x) (a y)

#print axioms Computed.realize
end FourSelmer.Pick
