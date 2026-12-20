module

public import CasselsArithmetic.LiftFourLocal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LiftFour
open Delta FourLift Absolute
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {τ : Places}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "W" => Z1 G M
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "S₄" => X.selmerGroup (L := Loc) τ 4
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

theorem zero_of_everywhere {s t : S} {x : Z} {f : Lift x}
    (m : H1pi _ _ x = s.val) (e : Everywhere τ f) :
    Evaluation τ s t 0 := by
  obtain ⟨y,d⟩ := QuotientAddGroup.mk'_surjective _ t.val
  refine ⟨x,y,f,fun _ => 0,m,d,?_,?_⟩
  · exact fun v => ⟨_,e v,choice_zero (e v) (e v) (FourLift.kummer τ _ d v)⟩
  · have k : MS.finiteInv (fun _ => 0) = 0 :=
      funext fun p => (ExactSum.finite_zero _ p).mpr rfl
    simp [total,k]

/-- Every four-Selmer lift annihilates every two-Selmer test. -/
theorem annihilates (u : Complete X τ) (s : S₄) (t : S) :
    pairing u (project X τ s) t = 0 := by
  obtain ⟨z,h⟩ := QuotientAddGroup.mk'_surjective _ s.val
  change H1pi _ _ z = _ at h
  have a : H1pi _ _ (rep z) = (project X τ s).val := by rw [← projected,h]; rfl
  have b : Everywhere τ (via z) :=
    (criterion _).mp (show H1pi _ _ z ∈ _ by rw [h]; exact s.property)
  apply ZMod.toRatAddCircle_injective 2
  exact (read u (zero_of_everywhere a b)).trans (map_zero _).symm

theorem inclusion (u : Complete X τ) :
    (project X τ).range ≤ (pairing u).ker := by
  rintro _ ⟨s,rfl⟩
  exact AddMonoidHom.ext (annihilates u s)

end LiftFour
end
end CasselsRelations.Arith
