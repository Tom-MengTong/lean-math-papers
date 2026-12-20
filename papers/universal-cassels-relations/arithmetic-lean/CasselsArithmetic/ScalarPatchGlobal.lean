module

public import CasselsArithmetic.ScalarPatchCount
public import CasselsArithmetic.ScalarPatchDetect
public import CasselsArithmetic.ScalarPatchBalance
public import CasselsArithmetic.ScalarPatchAdjust

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Filter
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} [Fintype J] {q l : J → ℕ}
  [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic]
  (h : Good r D) (c : Certified r o.d) (a : Admissible o D) (s : Atlas.Split D q l) (v : covered o r)
  (φ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (e : φ.degree = 2)

local notation "L₀" => φ.selmerGroup (L := Loc) τ
local notation "R" => φ.dual.selmerGroup (L := Loc) τ

include h c a v s e in
/-- Exactness of the finite error test on the quotient side of the isogeny.
The prescribed local classes need only be Kummer away from finitely many places. -/
theorem right_patch (w : (∀ pl, Raw φ pl)) (j : Finitely φ w) (k : KilledBy φ τ e w) :
    ∃ z : rawKernel φ.dual, ∀ u, forget φ u ((w - diag φ τ z) u) = 0 := by
  obtain ⟨fi,fi',cnt⟩ := equal_orders τ h c a s v φ e
  obtain ⟨S,tests⟩ := test_places φ τ e
  obtain ⟨x,hx⟩ := at_real φ τ e w
  obtain ⟨fin,silent⟩ := normalize φ τ e w j k x
  have z : ReadCover o D q := by
    refine ⟨a,s.all,⟨l,s.sp⟩,?_⟩
    intro r' m i
    let _ : Fact (q i).Prime := ⟨s.sp.pr i⟩
    exact avoid_admissible a m (s.sp.dv i)
  have small : Set.Finite {p : Nat.Primes | retained q p.val} := by
    have t : Set.Finite (insert (5:ℕ) (Set.range q)) := (Set.finite_range _).insert _
    apply (t.preimage (f := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective.injOn).subset
    intro p hp
    exact Or.imp_right (fun ⟨i,g⟩ => ⟨i,g.symm⟩) hp
  have fin' := eventually_cofinite.mp fin
  let P := (S ∪ small.toFinset) ∪ fin'.toFinset
  have hs : S ⊆ P := (Finset.subset_union_left.trans Finset.subset_union_left)
  have hk : ∀ p : Nat.Primes, retained q p.val → p ∈ P :=
    fun p y => Finset.mem_union_left _ (Finset.mem_union_right _ (small.mem_toFinset.mpr y))
  have f : confined φ P (w - diag φ τ x) := by
    refine ⟨hx,fun p hp => ?_⟩
    by_contra bad
    exact hp (Finset.mem_union_right _ (fin'.mem_toFinset.mpr bad))
  obtain ⟨y,hy⟩ := patches τ h c z v φ e P cnt.le
    (fun b l => tests b (fun p m => l p (hs m))) hk _ f silent
  refine ⟨x+y,?_⟩
  rw [map_add,← sub_sub]
  exact hy

end ScalarPatch
end
end CasselsRelations.Arith
