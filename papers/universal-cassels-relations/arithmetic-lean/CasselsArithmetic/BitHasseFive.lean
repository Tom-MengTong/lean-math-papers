module

public import CasselsArithmetic.BitHasseCup
public import CasselsArithmetic.MixedAxes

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

def unitFive := Units.mk0 (5:ℚ) (by norm_num)
def rootFive (hg : g^2 = 5) := Units.mk0 g (by intro e; rw [e] at hg; norm_num at hg)

theorem square : (rootFive hg)^2 =
    Units.map (algebraMap ℚ Closure).toMonoidHom unitFive := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change g^2 = algebraMap ℚ Closure 5
  rw [hg,map_ofNat]

def five (hg : g^2 = 5) : H :=
  ⟨TauCeti.kummerCocycle (square hg),TauCeti.kummerCocycle_mem_Z1 (square hg)⟩

theorem five_class : H1pi _ _ (five hg) = value unitFive := by
  rw [value,kummerMap_eq_kummerCocycleClass _ (square hg),kummerCocycleClass_def]
  rfl

theorem five_zero (s : G) : label (five hg) s = 0 ↔ s g = g := by
  rw [label_zero]
  change TauCeti.kummerCocycle (square hg) s = 0 ↔ _
  rw [TauCeti.kummerCocycle_eq_zero_iff,Units.ext_iff,AlgEquiv.smul_units_def,Units.coe_map,
    MonoidHom.coe_ofClass]
  rfl

theorem five_local {K : Type} [Field K] [CharZero K]
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (a : IsSquare (5:K)) (v : AbsoluteGaloisGroup K) :
    label (five hg) (absoluteGaloisGroupMap ι v) = 0 := by
  rw [five_zero]
  obtain ⟨z,d⟩ := a
  have q : (ι g)^2 = (algebraMap K (SeparableClosure K) z)^2 := by
    rw [← map_pow,hg,← map_pow,pow_two,← d,map_ofNat,map_ofNat]
  apply ι.injective
  erw [absoluteGaloisGroupMap_commutes ι v g]
  change v (ι g) = ι g
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e|e <;> rw [e] <;> simp

end BitHasse
end
end CasselsRelations.Arith
