module

public import CasselsArithmetic.DeltaEven
public import CasselsArithmetic.BlockReference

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

variable {J : Type} [Fintype J] (s₀ : J → Row)
  [∀ j, (Xcurve (s₀ j) D).IsElliptic] (u : ∀ j, Good (s₀ j) D)
  (co : ∀ j, Certified (s₀ j) o.d) (wo : ∀ j, covered o (s₀ j))

/-- The whole indexed family uses a single global choice. The finite
invariants of each absolute evaluation have finite support. -/
def Batch (x y : S) (b : AddCircle (1:ℚ)) : Prop :=
  ∃ (a : Data τ x y) (c : MS.LocalBr) (d : J → MS.LocalBr),
    a.κ = 0 ∧ Summands h h hg τ a c ∧ MS.Total c b ∧
    (∀ j, Summands h (u j) hg τ a (d j) ∧ Function.HasFiniteSupport (MS.finiteInv (d j)) ∧
      Profile h h (u j) hg τ x y (fun v => c v - d j v)) ∧
    ∑ j, total (d j) = ∑ j, total (fun v => c v - d j v)

include al cr wr co wo in
theorem batch {x y : S} (b : F) (ev : Even (Fintype.card J))
    (p : MS.FourValue X τ x y (ZMod.toRatAddCircle 2 b)) :
    Batch h hg τ s₀ u x y (ZMod.toRatAddCircle 2 b) := by
  obtain ⟨a,c,i,j,k⟩ := anchor h hg τ p
  choose d e f using fun z => move_total h h (u z) hg al cr (co z) wr (wo z) τ j k.support
  refine ⟨a,c,d,i,j,k,fun z => ⟨e z,(f z).1,
    joint_profile h h (u z) hg τ (together h h (u z) hg τ j (e z))⟩,?_⟩
  have t : (2:ℕ) • total c = 0 := by
    rw [split_total k,← map_nsmul,(show ∀ x : F, (2:ℕ) • x = 0 by decide) b,map_zero]
  refine (even_sum ev (fun z => total (d z)) t (fun z =>
    relative_two h h (u z) hg τ (f z).2)).trans ?_
  exact Finset.sum_congr rfl (fun z _ => total_sub k.support (f z).1)

def toTwo {m : ℕ} (e : m = 2) (x : (Xcurve r D).selmerGroup (L := Loc) τ m) :
    S := e ▸ x

theorem reindex_value {m : ℕ} (e : m = 2) {x y : (Xcurve r D).selmerGroup (L := Loc) τ m}
    {b : AddCircle (1:ℚ)} (p : MS.FourValue X τ x y b) :
    MS.FourValue X τ (toTwo τ e x) (toTwo τ e y) b := by
  subst m
  exact p

include al cr wr co wo in
theorem kernel_batch [(model (coeffA r D) (coeffB r D)).IsElliptic]
    (z : Blocks42.Chart r D τ L q h) (x y : Vec n) (ev : Even (Fintype.card J))
    {B : Alt n} (b : Signed.realized r τ n L q D B) :
    Batch h hg τ s₀ u (toTwo τ z.degree (z.into x)) (toTwo τ z.degree (z.into y))
      (ZMod.toRatAddCircle 2 (B.val x y)) :=
  batch h hg al cr wr τ s₀ u co wo _ ev
    (reindex_value τ z.degree ((z.restriction cr wr al b x y _).mpr rfl))

end Delta
end
end CasselsRelations.Arith
