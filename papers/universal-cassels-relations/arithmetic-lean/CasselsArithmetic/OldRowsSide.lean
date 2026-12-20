module

public import CasselsArithmetic.OldRowsCases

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
local notation "ζ" => Trace.rowVal r u
local notation "ζ'" => Trace.rowVal r (-u)

include e od np away in
omit [(Xcurve r D).IsElliptic] in
theorem single (d : ¬ p ∣ r.W.natAbs) (m : ‖ζ‖ < 1) : Trace.side (-u) r = 0 := by
  have a := free_label e od np away d m
  rw [label_value ((neg_sq u).trans e) od np away] at a
  have b : V (ι ζ') = 1 := by
    simpa using val_unique (x := ι ζ') (y := 1) (by rw [map_one,one_pow,a])
  have h : valuation K ζ' = 1 :=
    (ValuativeRel.isEquiv ((V).comap ι) (valuation K)).eq_one_iff_eq_one.mp b
  rw [← map_one (valuation K),Padic.valuation_eq_valuation_iff_norm_eq,norm_one] at h
  rw [Trace.side,Trace.unit_val h,Int.cast_zero]

omit [(Xcurve r D).IsElliptic] in
include e od np in
theorem neither (n : ¬p ∣ r.N.natAbs) : Trace.side u r = 0 ∧ Trace.side (-u) r = 0 := by
  rw [Trace.side,Trace.side,Trace.unit_val (clear e od np n),
    Trace.unit_val (clear ((neg_sq u).trans e) od np n),Int.cast_zero]
  exact ⟨rfl,rfl⟩

theorem flip_P : P' = T₀ + P := by
  rw [← sum_axes h hg,add_right_comm,two_zero,zero_add]

end OldRows
end
end CasselsRelations.Arith
