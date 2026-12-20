module

public import CasselsArithmetic.OldRowsSlopes

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldRows
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]

open Mixed Delta OldUnit
variable {r : Row} {D : ℕ} {g : Closure} [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5) (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {u : ℚ_[p]} (e : u^2 = 5) (l : τ g = algebraMap ℚ_[p] (SeparableClosure ℚ_[p]) u)
local notation "X" => Xcurve r D
local notation "Y" => ((Xcurve r D)⁄K)
local notation "T₀" => T r D
local notation "P" => globalLabel h hg
local notation "P'" => globalLabel h (opposite_label hg)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2

variable (od : 2 < p) (np : p ≠ 5) (away : ¬ p ∣ D)
local notation "U" => ι (targetX r D u)
local notation "U'" => ι (targetX r D (-u))
local notation "z" => Trace.rowVal r u
local notation "z'" => Trace.rowVal r (-u)

include e od np away in
omit [(Xcurve r D).IsElliptic] in
theorem label_value (r : Row) : V (ι (targetX r D u)) = V (ι (Trace.rowVal r u))^2 := by
  rw [target_factor r D u e,map_mul,map_mul,map_pow,map_mul,map_mul,map_pow,
    OldUnit.unit (nat_norm (pp.out.coprime_iff_not_dvd.mpr away)),
    OldUnit.unit (basic_units e od np).2.2,one_mul,one_mul]
  rfl

include e od np away in
omit [(Xcurve r D).IsElliptic] in
theorem label_gap (r : Row) : V (ι (targetX r D u) - ι (targetX r D (-u))) = V (ι (r.W:K))^2 := by
  have q := (split_sizes e od np away r).2.2.1
  rw [← norm_pow] at q
  rw [← map_sub,← map_pow,← map_pow]
  have b := Padic.valuation_eq_valuation_iff_norm_eq.mpr q
  have l := ValuativeRel.isEquiv ((V).comap ι) (valuation K)
  exact le_antisymm ((l _ _).mpr b.le) ((l _ _).mpr b.ge)

omit [(Xcurve r D).IsElliptic] in
theorem factor_small {a : ℤ} (d : p ∣ a.natAbs) : V (ι (a:K)) < 1 := by
  apply OldUnit.small
  rw [← PadicInt.coe_intCast,← PadicInt.norm_def,small_iff,map_intCast]
  exact Trace.of_dvd d

omit [(Xcurve r D).IsElliptic] in
theorem factor_unit {a : ℤ} (d : ¬p ∣ a.natAbs) : V (ι (a:K)) = 1 :=
  OldUnit.unit (int_norm (pp.out.coprime_iff_not_dvd.mpr d))

omit [(Xcurve r D).IsElliptic] in
theorem factor_product (r : Row) (e : u^2 = 5) :
    V (ι (Trace.rowVal r u))*V (ι (Trace.rowVal r (-u))) = V (ι (r.N:K)) := by
  rw [← map_mul,← map_mul,Trace.abs_norm r e]

end OldRows
end
end CasselsRelations.Arith
