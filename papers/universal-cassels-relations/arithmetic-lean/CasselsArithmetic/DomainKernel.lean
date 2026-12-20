module

public import CasselsArithmetic.DomainChart
public import CasselsArithmetic.StatementForm
public import CasselsArithmetic.FlexibleIndex

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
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

open Statement LinearMap
/-- A primary coordinate map on the actual vector space. -/
def primary : V t →ₗ[F] (J → F) :=
  ((alpha t s).comp (forget t).toAddMonoidHom).toZModLinearMap 2

/-- K is defined using the set of split prime divisors of D. -/
def K : Submodule F (V t) :=
  ker (primary t (Flexible.indexing t.adm).choose_spec)

omit [Fintype I] in
theorem vanish_iff {J' : Type} [Fintype J'] {q' l' : J' → ℕ} (s' : Split D q' l')
    (x : Pure t) : alpha t s x = 0 ↔ alpha t s' x = 0 := by
  constructor
  · intro e
    obtain ⟨z,rfl,u⟩ := representative t s e
    exact vanishing t s' z u
  intro e
  obtain ⟨z,rfl,u⟩ := representative t s' e
  exact vanishing t s z u

omit [Fintype I] in
/-- Neither the ordering nor the chosen roots affect K. -/
theorem mem (x : V t) : x ∈ K t ↔ alpha t s (forget t x) = 0 :=
  vanish_iff t (Flexible.indexing t.adm).choose_spec s (forget t x)

omit [Fintype I] in
theorem equals : K t = ker (primary t s) :=
  Submodule.ext fun x => mem t s x

include s in
omit [Fintype I] in
theorem on_signed {n : ℕ} {k : Vec n →+ (J → F)} {A : Vec n →+ S}
    (w : OnK (q := q) t k A) (x : Vec n) :
    (forget t).symm (Atlas.project t (A x)) ∈ K t := by
  let _ : (X).IsElliptic := (G).elliptic.2
  rw [mem t s,AddEquiv.apply_symm_apply]
  exact vanishing t s (A x) (w.tag x).zero

end Domain
end
end CasselsRelations.Arith
