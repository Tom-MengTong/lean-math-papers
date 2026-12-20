module

public import CasselsArithmetic.StatementCochain

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Conclusion
open Primes CasselsRelations.Frame Atlas Statement Module LinearMap
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places} (t : Data o b D g τ)
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 90000
local notation "U" => I → F
local notation "Z" => AddCircle (1 : ℚ)
local notation "ι" => ZMod.toRatAddCircle 2

/-- Each row contributes a sum of local invariants on its own two-torsion
in Sha. The inputs use the same two vectors of the marked space. -/
def Values (x y : V t) (z : I → Z) : Prop :=
  ∀ i, let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
       DescentTwo.ByLifts (X := Xcurve (b i) D) τ (projectSha t i x) (projectSha t i y) (z i)

theorem well_defined (x y : V t) : ∃! z, Values t x y z := by
  refine ⟨fun i => ι (Φ t (Pi.single i 1) x y),fun i => (cochain t i x y _).mpr rfl,?_⟩
  intro z hz
  exact funext fun i => ((cochain t i x y _).mp (hz i)).symm

theorem read_sum (u : U) {x y : V t} {z : I → Z} (w : Values t x y z) :
    ∑ i : Trace.Pick u, z i.val = ι (Φ t u x y) := by
  rw [Statement.sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => ((cochain t i.val x y _).mp (w i.val)).symm

/-- No choice of lifts occurs in the definition of the relation. -/
def Holds (u : U) : Prop := ∀ x y z, Values t x y z → ∑ i : Trace.Pick u, z i.val = 0

theorem holds_iff (u : U) : Holds t u ↔ u ∈ ker (Φ t) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨z,w,_⟩ := well_defined t x y
    apply ZMod.toRatAddCircle_injective 2
    rw [← read_sum t u w,e x y z w,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  · intro e x y z h
    rw [read_sum t u h,e,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem obstruction (u : U) :
    u ∉ ker (Φ t) ↔ ∃ x y z, Values t x y z ∧ ∑ i : Trace.Pick u, z i.val ≠ 0 := by
  rw [← holds_iff,Holds]
  push Not
  rfl

end Conclusion
end
end CasselsRelations.Arith
