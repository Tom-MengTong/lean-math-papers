module

public import CasselsArithmetic.FixedTwistBlocks

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]

scoped instance valExt (p : ℕ) [Fact p.Prime] : ValuativeRel (SeparableClosure ℚ_[p]) :=
  algebraicExtensionValuativeRel ℚ_[p] _

scoped instance valCompat (p : ℕ) [Fact p.Prime] :
    ValuativeExtension ℚ_[p] (SeparableClosure ℚ_[p]) :=
  algebraicExtension_valuativeExtension ℚ_[p] _

theorem unit {x : K} (b : ‖x‖ = 1) : V (ι x) = 1 := by
  have hw := ValuativeRel.isEquiv ((V).comap ι) (valuation K)
  apply hw.eq_one_iff_eq_one.mpr
  rw [← map_one (valuation K),Padic.valuation_eq_valuation_iff_norm_eq,b,norm_one]

theorem small {x : K} (b : ‖x‖ < 1) : V (ι x) < 1 := by
  have hw := ValuativeRel.isEquiv ((V).comap ι) (valuation K)
  apply hw.lt_one_iff_lt_one.mpr
  rw [← map_one (valuation K),lt_iff_not_ge,Padic.valuation_le_valuation_iff_norm_le,norm_one]
  exact not_le.mpr b

theorem val_two (o : 2 < p) : V 2 = 1 := by
  have e : p.Coprime 2 := pp.out.coprime_iff_not_dvd.mpr
    (fun d => not_le.mpr o (Nat.le_of_dvd (by decide) d))
  simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using unit (nat_norm e)

theorem val_unique {x y : C} (k : (V x)^2 = (V y)^2) : V x = V y :=
  (pow_left_strictMonoOn₀ (by decide : (2:ℕ) ≠ 0)).injOn zero_le zero_le k

theorem norm_product {x : C} {y : K} (σ : G) (k : V (x*σ x) = V (ι y)^2) :
    V x = V (ι y) := by
  rw [map_mul,σ.valuation_eq,← sq] at k
  exact val_unique k

end OldUnit
end
end CasselsRelations.Arith
