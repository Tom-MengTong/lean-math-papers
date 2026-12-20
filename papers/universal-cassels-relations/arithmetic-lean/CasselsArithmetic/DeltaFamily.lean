module

public import CasselsArithmetic.DeltaPlace
public import CasselsArithmetic.DeltaLinear
public import CasselsArithmetic.AllPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
open Primes CasselsRelations.Frame
variable {r s t : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] [(Xcurve t D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {q : Site n I → ℕ}
  (h : Good r D) (k : Good s D) (l : Good t D) (hg : g^2 = 5)
  (al : Aligned o L q D) (cr : Certified r o.d) (cs : Certified s o.d) (ct : Certified t o.d)
  (wr : covered o r) (ws : covered o s) (wt : covered o t) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

def Rep (x : S) (v : Place) (z : Z1 (AbsoluteGaloisGroup (Loc v)) ((X⁄(Loc v)).TorsionCoeff 2)) :
    Prop := H1pi _ _ z = (Xcurve r D).torsionRes (τ v) 2 x.val

omit [(Xcurve r D).IsElliptic] in
theorem rep_exists (x : S) (v : Place) : ∃ z, Rep τ x v z :=
  QuotientAddGroup.mk'_surjective _ _

theorem local_mem (x : S) (v : Place) :
    (Xcurve r D).torsionRes (τ v) 2 x.val ∈ (ordMap X (Loc v)).range :=
  (((Xcurve r D).mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ (two_unit ℚ)).mp
    x.property) v

include al cr cs wr ws in
theorem on_row (x : S) (v : Place) {z} (e : Rep τ x v z) :
    point (localize (τ v) (rows h k hg)) z := by
  rw [point_iff,rows_two,show H1pi _ _ z = _ from e]
  exact (all_compatible h k hg al cr cs wr ws τ v _).mpr (local_mem τ x v)

def At (x y : S) (v : Place) (c : Br (Loc v)) : Prop :=
  ∀ a b, Rep τ x v a → Rep τ y v b →
    Value (localize (τ v) (rows h k hg)) (localize (τ v) (rows h l hg)) a b c

include al cr cs ct wr ws wt in
theorem at_unique (x y : S) (v : Place) : ∃! c, At h k l hg τ x y v c := by
  obtain ⟨a,ia⟩ := rep_exists τ x v
  obtain ⟨b,ib⟩ := rep_exists τ y v
  obtain ⟨c,p,u⟩ := unique (on_row h k hg al cr cs wr ws τ x v ia)
    (on_row h l hg al cr ct wr wt τ x v ia) (on_row h k hg al cr cs wr ws τ y v ib)
    (on_row h l hg al cr ct wr wt τ y v ib)
  refine ⟨c,fun a' b' ja jb => p.congr ?_ ?_,fun t e => u t (e a b ia ib)⟩
  · exact Eq.trans ia (Eq.symm ja)
  · exact Eq.trans ib (Eq.symm jb)

def Profile (x y : S) (c : MS.LocalBr) : Prop := ∀ v, At h k l hg τ x y v (c v)

include al cr cs ct wr ws wt in
theorem profile_unique (x y : S) : ∃! c, Profile h k l hg τ x y c := by
  have f := at_unique h k l hg al cr cs ct wr ws wt τ x y
  choose z e using fun v => (f v).exists
  exact ⟨z,e,fun c hc => funext fun v => (f v).unique (hc v) (e v)⟩

end Delta
end
end CasselsRelations.Arith
