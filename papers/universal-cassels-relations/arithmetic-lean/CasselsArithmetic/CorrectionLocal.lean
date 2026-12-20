module

public import CasselsArithmetic.FourLiftPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Correction
open Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "V" => X.TorsionCoeff 2
local notation "Z" => Z1 G V
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

/-- The general formula at one place. The offset z is allowed to be
any two-cocycle with the given representative. -/
theorem at_place (p : Lift x) (f : Raised x) (y : Z) (κ : G × G → U)
    (z : Z2 G U)
    (e : ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h) - κ (g,h))
    (l : Lift x) (c : Br K) :
    (∃ γ, corrected f y κ (FourLift.identity X) l γ ∧ unitsRepH2Equiv K (H2pi _ _ γ) = c) ↔
      l.onCurve (FourLift.identity X) ∧ term y l p = c - unitsRepH2Equiv K (H2pi _ _ z) := by
  obtain ⟨t,w,a⟩ := cup (diff l p) y
  change unitsRepH2Equiv K (H2pi _ _ t) = term y l p at w
  have h (g k : G) : (t+z).val (g,k) = weil ((FourLift.identity X).two (residual l f g))
      (g • (FourLift.identity X).two (y.val k)) - κ (g,k) := by
    change t.val (g,k) + z.val (g,k) = _
    rw [a,e,← map_smul,Mark.weil_eq,← residual_sub l p f,weil_sub]
    abel
  constructor
  · rintro ⟨γ,k,rfl⟩
    have b : γ = t+z := by
      apply Subtype.ext
      funext ⟨g,u⟩
      exact (k.2 g u).trans (h g u).symm
    exact ⟨k.1, by rw [b,map_add,map_add,w,add_sub_cancel_right]⟩
  rintro ⟨i,k⟩
  refine ⟨t+z,⟨i,h⟩,?_⟩
  rw [map_add,map_add,w,k,sub_add_cancel]

end Correction
end
end CasselsRelations.Arith
