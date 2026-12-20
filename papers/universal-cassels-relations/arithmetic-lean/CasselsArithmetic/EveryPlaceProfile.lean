module

public import CasselsArithmetic.EveryPlaceJoint
public import CasselsArithmetic.DeltaEven

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace EveryPlace
open Primes CasselsRelations.Frame Delta
variable {r s : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {o : Old I}
  (h : Good r D) (k : Good s D) (hg : g^2 = 5)
  (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "into" => ZMod.toRatAddCircle 2

include a c b v w
theorem at_unique (x y : S) (i : Place) : ∃! z, At h h k hg τ x y i z := by
  obtain ⟨p,r⟩ := rep_exists τ x i
  obtain ⟨q,s⟩ := rep_exists τ y i
  obtain ⟨z,t,u⟩ := Delta.unique (on_row h h hg a c c v v τ x i r)
    (on_row h k hg a c b v w τ x i r) (on_row h h hg a c c v v τ y i s)
    (on_row h k hg a c b v w τ y i s)
  refine ⟨z,fun p' q' r' s' => t.congr ?_ ?_,fun _ e => u _ (e p q r s)⟩
  · exact Eq.trans r (Eq.symm r')
  exact Eq.trans s (Eq.symm s')

theorem profile (x y : S) : ∃! z, Profile h h k hg τ x y z := by
  have f := at_unique h k hg a c b v w τ x y
  choose z e using fun i => (f i).exists
  exact ⟨z,e,fun t ht => funext fun i => (f i).unique (ht i) (e i)⟩

theorem binary (x y : S) : ∃! z : F, Relative h h k hg τ x y (into z) := by
  obtain ⟨z,e,f⟩ := profile h k hg a c b v w τ x y
  have j : total z ∈ (into).range := by
    rw [ZMod.toRatAddCircle_range,AddSubgroup.torsionBy.nsmul_iff]
    exact relative_two h h k hg τ (x := x) (y := y) ⟨z,e,rfl⟩
  obtain ⟨i,ui⟩ := j
  refine ⟨i,⟨z,e,ui.symm⟩,?_⟩
  rintro j ⟨z',e',eq⟩
  apply ZMod.toRatAddCircle_injective 2
  rw [ui,← eq,f _ e']

end EveryPlace
end
end CasselsRelations.Arith
