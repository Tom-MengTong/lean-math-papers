module

public import CasselsArithmetic.AtlasSupport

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

open FixedTwist GlobalTag
variable {C H : Type} [AddCommGroup C] [AddCommGroup H] (p : C →+ (J → F))
  (A : C →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (r : H →+ (J → F))
  (B : H →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
local notation "ε" => eps ∘ q
local notation "W" => Trace.levels o b Trace.W
local notation "N" => Trace.levels o b Trace.M
local notation "H₀" => Trace.levels o b Trace.orient
local notation "V" => vec o q
local notation "V'" => barVec o q

structure OnK : Prop where
  tag : let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
        ∀ x, Secondary (A x).val (Primes.scalar q (dot ε (p x)) 0 (p x))
  ok : ∀ x, passes D q (p x) (dot ε (p x)) 1

structure OnH : Prop where
  tag : let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
        ∀ x, Primary (B x).val (Primes.scalar q 0 0 (r x))
  ok : ∀ x, passes D q (r x) 0 0

include s
theorem kk (k : OnK (q := q) t p A) (x y : C) (u : U) (e : Trace.total I u = 0) :
    atPair t (A x) (A y) u = ∑ i, N u i * pair (V' i) (V' i) (p x) (p y) := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : ∀ i, (Xcurve (Trace.active b u i) D).IsElliptic :=
    fun i => (t.good i.val).elliptic.2
  let z := setup t s u e
  have alt (x) := MarkedCup.diagonal z (t.good t.ref) t.root (bs u) τ
    (t.complete t.ref) (fun i => t.complete i.val) (A x)
  rw [chosen t s _ _ _ e,← nrow]
  exact Response.kk z (t.good t.ref) t.root (bs u) τ p A alt k.tag k.ok x y

theorem kh (k : OnK (q := q) t p A) (d : OnH (q := q) t r B) (x : C) (y : H) (u : U) (e : u ∈ (F₀).J) :
    atPair t (A x) (B y) u = ∑ i, H₀ u i * pair (V' i) (V i) (p x) (r y) := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : ∀ i, (Xcurve (Trace.active b u i) D).IsElliptic :=
    fun i => (t.good i.val).elliptic.2
  have ev : Trace.total I u = 0 := e.1
  obtain ⟨m,j⟩ := ((Trace.norm_test t.cert t.cv u).mp e).2
  rw [chosen t s _ _ _ ev,← hrow]
  exact Response.kh (setup t s u ev) (t.good t.ref) t.root (bs u) τ j (k.tag x) (d.tag y)

theorem hh (d : OnH (q := q) t r B) (x y : H) (u : U) (e : u ∈ (F₀).J₀) :
    atPair t (B x) (B y) u = ∑ i, W u i * pair (V i) (V i) (r x) (r y) := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : ∀ i, (Xcurve (Trace.active b u i) D).IsElliptic :=
    fun i => (t.good i.val).elliptic.2
  have ev : Trace.total I u = 0 := e.1.1
  let z := setup t s u ev
  obtain ⟨m,j⟩ := ((Trace.norm_test t.cert t.cv u).mp e.1).2
  have hz : Trace.H o (Trace.active b u) = 0 := (hrow u).trans e.2
  have alt (x) := MarkedCup.diagonal z (t.good t.ref) t.root (bs u) τ
    (t.complete t.ref) (fun i => t.complete i.val) (B x)
  rw [chosen t s _ _ _ ev,← wrow]
  exact Response.hh z (t.good t.ref) t.root (bs u) τ j hz r B alt d.tag d.ok x y

end Atlas
end
end CasselsRelations.Arith
