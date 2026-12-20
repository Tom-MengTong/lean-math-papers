module

public import CasselsArithmetic.AtlasValue
public import CasselsArithmetic.MarkedCupSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

structure Split (D : ℕ) (q l : J → ℕ) : Prop where
  sp : SplitData D q l
  all : ∀ p : ℕ, p.Prime → (p ∣ D ∧ nb p 5 = 0 ↔ ∃ i, q i = p)

theorem split_aligned {n : ℕ} {L : Tail n P} {f : Site n P → ℕ} (e : Aligned o L f D) :
    ∃ l, Split D f l := by
  obtain ⟨l,p⟩ := from_aligned e
  exact ⟨l,p,e.split⟩

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

variable (s : Split D q l)
local notation "sites" => fun p : ℕ => ∃ i, q i = p
local notation "active" => Trace.active b
local notation "bs" => fun u => fun i : Trace.Pick u => t.good (Subtype.val i)
local notation "g₀" => t.good t.ref

omit [Fintype J] in
theorem setup (s : Split D q l) (u : U) (e : Trace.total I u = 0) :
    Survey.Setup (b t.ref) (Trace.active b u) D o q l :=
  ⟨t.adm,t.cert t.ref,t.cv t.ref,fun i => t.cert i.val,fun i => t.cv i.val,s.sp,s.all,
    (Trace.total_zero _).mp e⟩

theorem nrow (u : U) :
    LocalEight.N o (Trace.active b u) = Trace.levels o b Trace.M u :=
  funext fun i => (Trace.levels_at _ _ _ _ i).symm

theorem hrow (u : U) :
    Trace.H o (Trace.active b u) = Trace.levels o b Trace.orient u :=
  funext fun i => (Trace.levels_at _ _ _ _ i).symm

theorem wrow (u : U) :
    LocalEight.W o (Trace.active b u) = Trace.levels o b Trace.W u :=
  funext fun i => (Trace.levels_at _ _ _ _ i).symm

include s in
omit [Fintype J] in
theorem chosen (x y : S) (u : U) (e : Trace.total I u = 0) :
    let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
    let _ : ∀ i, (Xcurve (Trace.active b u i) D).IsElliptic :=
      fun i => (t.good i.val).elliptic.2
    atPair t x y u = Survey.response (setup t s u e) (t.good t.ref) t.root (bs u) τ x y := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : ∀ i, (Xcurve (Trace.active b u i) D).IsElliptic :=
    fun i => (t.good i.val).elliptic.2
  rw [atPair_apply]
  exact (MarkedCup.sum (setup t s u e) (t.good t.ref) t.root (bs u) τ
    (t.complete t.ref) (fun i => t.complete i.val) x y).symm

end Atlas
end
end CasselsRelations.Arith
