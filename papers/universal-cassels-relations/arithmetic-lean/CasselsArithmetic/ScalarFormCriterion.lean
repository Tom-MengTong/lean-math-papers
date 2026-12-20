module

public import CasselsArithmetic.DomainKernel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement Domain
omit [Fintype I] in
theorem criterion (w : J → F) (ok : passes D q w 0 0) {u : ℚˣ}
    (e : (u:ℚ) = scalar q 0 0 w) :
    let _ : (X).IsElliptic := (G).elliptic.2
    value u ∈ liftSpace (b t.ref) D τ ↔ w ∈ LinearMap.range (primary t s) := by
  let _ : (X).IsElliptic := (G).elliptic.2
  dsimp only
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨(forget t).symm (Atlas.project t z),?_⟩
    exact label_eq t s z w ⟨⟨u,e,hz⟩,ok⟩
  rintro ⟨x,rfl⟩
  obtain ⟨z,_,⟨a,ha,hz⟩,_⟩ := alpha_spec t s (forget t x)
  have eq : a = u := Units.ext (ha.trans e.symm)
  exact ⟨z,hz.trans (congrArg value eq)⟩

end ScalarForm
end
end CasselsRelations.Arith
