module

public import CasselsArithmetic.EveryPlaceJoint
public import CasselsArithmetic.GlobalTagChart
public import CasselsArithmetic.OldAtBlocks
public import CasselsArithmetic.LocalEightMoving
public import CasselsArithmetic.LocalEightInert

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  {g : Closure} [(Xcurve r D).IsElliptic] [∀ i, (Xcurve (b i) D).IsElliptic]
  {h : Good r D} {w : ∀ i, Good (b i) D} {hg : g^2 = 5} {τ : Places}
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

/-- Input data for a single coefficient support. The reference row need not
belong to the support. No dimension, shape, or size condition on the twist. -/
structure Setup (r : Row) (b : I → Row) (D : ℕ) (o : Old P) (q l : J → ℕ) : Prop where
  adm : Admissible o D
  ref : Certified r o.d
  cv : covered o r
  cert : ∀ i, Certified (b i) o.d
  cov : ∀ i, covered o (b i)
  sp : SplitData D q l
  all : ∀ p : ℕ, p.Prime → (p ∣ D ∧ nb p 5 = 0 ↔ ∃ i, q i = p)
  ev : Even (Fintype.card I)

/-- The entries are actual local Brauer classes of the relative evaluations. -/
structure Table (h : Good r D) (hg : g^2 = 5) (w : ∀ i, Good (b i) D) (τ : Places)
    (x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2) where
  ξ : Z
  ζ : Z
  ex : H1pi _ _ ξ = x.val
  ey : H1pi _ _ ζ = y.val
  c : I → MS.LocalBr
  profile : ∀ i, Profile h h (w i) hg τ x y (c i)

def eight {s : Row} [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5) : Eight (rows h k hg) :=
  Classical.choice (Delta.extend_eight (markedBasis h hg).equiv _)
variable (u : Setup r b D o q l)
    {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}
    (t : Table h hg w τ x y)
local notation "xs" => fun v => Delta.localRep (τ v) t.ξ
local notation "ys" => fun v => Delta.localRep (τ v) t.ζ
local notation "cs" => fun v i => t.c i v
local notation "ref₈" => eight h h hg
local notation "rows₈" => fun i => eight h (w i) hg

omit [Fintype I] in
theorem Table.rep_left (v : Place) : Delta.Rep τ x v (xs v) := by
  unfold Delta.Rep
  rw [local_class,t.ex]

omit [Fintype I] in
theorem Table.rep_right (v : Place) : Delta.Rep τ y v (ys v) := by
  unfold Delta.Rep
  rw [local_class,t.ey]

omit [Fintype I] in
theorem Table.mem_left (v : Place) :
    H1pi _ _ (xs v) ∈ (ordMap (Xcurve r D) (Loc v)).range := by
  rw [show H1pi _ _ (xs v) = _ from t.rep_left v]
  exact local_mem τ x v

omit [Fintype I] in
theorem Table.mem_right (v : Place) :
    H1pi _ _ (ys v) ∈ (ordMap (Xcurve r D) (Loc v)).range := by
  rw [show H1pi _ _ (ys v) = _ from t.rep_right v]
  exact local_mem τ y v

omit [Fintype J] in
include u in
theorem Table.known (v : Place) :
    LocalEight.Known h hg w (τ v) (xs v) (ys v) (cs v) := by
  have a := t.rep_left v
  have d := t.rep_right v
  exact ⟨EveryPlace.on_row h h hg u.adm u.ref u.ref u.cv u.cv τ y v d,
    fun i => ⟨EveryPlace.on_row h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ y v d,
      t.profile i v _ _ a d⟩⟩

omit [(Xcurve r D).IsElliptic] in
theorem project_at (v : Place) (z : Z) (σ : AbsoluteGaloisGroup (Loc v)) :
    (localRep (τ v) z).val σ =
      WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) (τ v) 2
        (z.val (absoluteGaloisGroupMap (τ v) σ)) := by
  unfold localRep
  erw [cocyclesMap1_apply]

omit [Fintype I] in
theorem Table.finite (i : I) : Function.HasFiniteSupport (MS.finiteInv (t.c i)) :=
  finite_profile h h (w i) hg τ (t.profile i)

theorem Table.finite_value (p : ℕ) [pp : Fact p.Prime] :
    (∑ i, MS.finiteInv (t.c i) ⟨p,pp.out⟩) = invMap ℚ_[p] (∑ i, t.c i (finitePlace p)) :=
  (map_sum (invMap ℚ_[p]) (fun i => t.c i (finitePlace p)) _).symm

end Survey
end
end CasselsRelations.Arith
