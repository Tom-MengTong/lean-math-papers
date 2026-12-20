module

public import CasselsArithmetic.FlexibleRead
public import CasselsArithmetic.FlexiblePlane
public import CasselsArithmetic.FlexibleSquare
public import CasselsArithmetic.FlexibleSecondary
public import CasselsArithmetic.FlexibleIndex

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas GlobalTag

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

open FixedTwist
local notation "W" => Trace.levels o b Trace.W
local notation "V" => vec o q
variable (s : Split D q l)

/-- The last arithmetic test annihilates the full ordinary pairing at
*every* admissible parameter, including twists outside all the frames. -/
theorem universal (u : U) (e : u ∈ (F₀).J₁) : Rel t u := by
  let _ : (X).IsElliptic := (t.good t.ref).elliptic.2
  obtain ⟨l,s⟩ := indexing t.adm
  have z : W u = 0 := e.2
  intro x y
  obtain ⟨x,a,rfl,xa⟩ := normalized t s x
  obtain ⟨y,d,rfl,yd⟩ := normalized t s y
  rw [Flexible.read t s x y a d u e.1 xa yd,z]
  simp

/-- The middle test annihilates every pure group of dimension two.
If there is any nonempty positive label, transposition gives a
nontrivial pure class with empty positive label. -/
theorem plane (u : U) (e : u ∈ (F₀).J₀) (size : Nat.card (Pure t) = 4) : Rel t u := by
  let _ : (X).IsElliptic := (t.good t.ref).elliptic.2
  obtain ⟨l,s⟩ := indexing t.adm
  have rad (z : S) (hz : labels D (axis D) (b t.ref) τ (z,0)) :
      ∀ y, Atlas.phi t u (Atlas.project t z) y = 0 := by
    intro y
    obtain ⟨y,d,rfl,yd⟩ := normalized t s y
    rw [Flexible.read t s z y 0 d u e hz yd]
    simp [pair,dot]
  intro x y
  obtain ⟨z,w,rfl,zw⟩ := normalized t s x
  by_cases d : w = 0
  · subst w
    exact rad z zw y
  obtain ⟨k,nk,pk⟩ := transpose s zw.2 d
  obtain ⟨v,nv,tv⟩ := secondary (t.good t.ref) (t.cert t.ref) t.adm (t.cv t.ref) s k nk pk τ
  have p0 : labels D (axis D) (b t.ref) τ (v,0) := by
    refine ⟨⟨1,by simp [scalar,mag,sign],?_⟩,(s.sp.target_passes 0).mpr fun y => map_zero _⟩
    simpa [value] using tv.zero
  exact plane_zero t u size (Atlas.project t v) nv (rad v p0) _ _

end Flexible
end
end CasselsRelations.Arith
