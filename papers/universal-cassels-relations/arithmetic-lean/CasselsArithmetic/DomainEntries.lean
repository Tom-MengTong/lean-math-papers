module

public import CasselsArithmetic.DomainFilters
public import CasselsArithmetic.CoordinateAdapted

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

open Statement
variable {n r : ℕ}
  (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (w : Adapted t A B)

include w
omit [Fintype I] in
theorem inside (x : Vec n) : inclusion t A x ∈ K t := by
  obtain ⟨_,L,f,a,z,_,h,_⟩ := w
  obtain ⟨j,p⟩ := split_aligned z
  exact on_signed t p h x

theorem entries (u : U) :
    (ZeroKK t u → (table t A B u).1 = 0) ∧
    (ZeroKV t u → (table t A B u).2.1 = 0) := by
  constructor
  · intro e
    funext ⟨j,i⟩
    rw [Atlas.top,← pull]
    exact e _ (inside t A B w _) _ (inside t A B w _)
  intro e
  funext ⟨i,j⟩
  rw [Atlas.across,← pull]
  exact e _ (inside t A B w _) (inclusion t B (unitVec j))

end Domain
end
end CasselsRelations.Arith
