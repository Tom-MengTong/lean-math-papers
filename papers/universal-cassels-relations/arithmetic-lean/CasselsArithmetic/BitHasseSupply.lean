module

public import CasselsArithmetic.BitHasseSolve
public import CasselsArithmetic.BitHasseFive
public import CasselsArithmetic.BitHassePrescribe

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "U" => KummerCoeff ℚ 2
local notation "H" => Z1 G U
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {g : Closure} (hg : g^2 = 5)

theorem five_supplies (τ : Places) : Supplies τ (five hg) := by
  intro c k s
  have van (v : Place) (t : IsSquare (5:Loc v)) : brBaseChange ℚ (Loc v) (image k) = 0 := by
    rw [image_res (τ v)]
    exact (image_zero _).mpr (s v (five_local hg _ t))
  have real : brBaseChange ℚ ℝ (image k) = 0 :=
    van .real (show IsSquare (5:ℝ) from ⟨Real.sqrt 5,(Real.mul_self_sqrt (by norm_num)).symm⟩)
  obtain ⟨a,e⟩ := prescribe (image k) unitFive (image_two k) real (by
    intro p t
    apply van
    change IsSquare (algebraMap ℚ _ (5:ℚ)) at t
    rwa [map_ofNat] at t)
  obtain ⟨y,i⟩ := QuotientAddGroup.mk'_surjective _ (value a)
  exact ⟨y,e.trans (image_cup (five hg) y (five_class hg) i).symm⟩

end BitHasse
end
end CasselsRelations.Arith
