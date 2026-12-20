module

public import CasselsArithmetic.FlexibleGraph
public import CasselsArithmetic.FlexibleNormalize
public import CasselsArithmetic.AtlasKernel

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

include s in
theorem read (x y : S) (a d : J → F) (u : U) (e : u ∈ (F₀).J₀) :
    let _ : (X).IsElliptic := (t.good t.ref).elliptic.2
    labels D q (b t.ref) τ (x,a) → labels D q (b t.ref) τ (y,d) →
    Atlas.phi t u (Atlas.project t x) (Atlas.project t y) = ∑ i, W u i * pair (V i) (V i) a d := by
  let _ : (X).IsElliptic := (t.good t.ref).elliptic.2
  dsimp only
  intro xa yd
  let M := graph s (b t.ref) τ
  let f : M →+ (J → F) := (AddMonoidHom.snd _ _).comp M.subtype
  let L : M →+ S := (AddMonoidHom.fst _ _).comp M.subtype
  have p : OnH (q := q) t f L := ⟨fun x => x.property.1,fun x => x.property.2⟩
  rw [pull]
  exact Atlas.hh t s f L p ⟨(x,a),xa⟩ ⟨(y,d),yd⟩ u e

include s in
omit [Fintype I] in
theorem normalized (x : Pure t) :
    let _ : (X).IsElliptic := (t.good t.ref).elliptic.2
    ∃ (y : S) (w : J → F), Atlas.project t y = x ∧ labels D q (b t.ref) τ (y,w) := by
  obtain ⟨z,rfl⟩ := onto t x
  exact normalize (t.good t.ref) (t.cert t.ref) t.adm (t.cv t.ref) s z

end Flexible
end
end CasselsRelations.Arith
