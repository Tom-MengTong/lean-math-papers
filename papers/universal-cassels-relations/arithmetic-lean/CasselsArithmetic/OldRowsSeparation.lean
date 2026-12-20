module

public import CasselsArithmetic.OldRowsSizes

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

variable {d : ℕ} (c : Certified r d)
omit [(Xcurve r D).IsElliptic] in
include c in
theorem disjoint (m : p ∣ r.N.natAbs) : ¬p ∣ r.W.natAbs := by
  intro n
  have h : (r.a : ZMod p)^2 = 80*(r.N:ZMod p)^2 + 20*(r.W:ZMod p)^4 := by
    rw [show 4 = 2*2 by rfl,pow_mul,row_identity]
    simp only [Row.a,Row.N]
    push_cast
    ring
  rw [Trace.of_dvd m,Trace.of_dvd n] at h
  have j : (r.a : ZMod p) = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa using h)
  exact (c.atW p pp.out n).2 (by simp [j])

omit [(Xcurve r D).IsElliptic] in
include e od np in
theorem bounded (r : Row) : ‖Trace.rowVal r u‖ ≤ 1 := by
  apply (Padic.nonarchimedean _ _).trans
  rw [norm_mul,(basic_units e od np).2.1,one_mul]
  exact max_le (Padic.norm_int_le_one _) (Padic.norm_int_le_one _)

omit [(Xcurve r D).IsElliptic] in
include e od np in
theorem clear (m : ¬p ∣ r.N.natAbs) : ‖ζ‖ = 1 := by
  have eq : ‖ζ‖ * ‖ζ'‖ = 1 := by
    rw [← norm_mul,Trace.abs_norm r e,int_norm (pp.out.coprime_iff_not_dvd.mpr m)]
  exact le_antisymm (bounded e od np r) (eq.symm.le.trans
    (mul_le_of_le_one_right (norm_nonneg _) (bounded ((neg_sq _).trans e) od np r)))

omit [(Xcurve r D).IsElliptic] in
include e od np in
theorem choice (m : p ∣ r.N.natAbs) : ‖ζ‖ < 1 ∨ ‖ζ'‖ < 1 := by
  by_contra! u
  have t := factor_small m
  rw [← factor_product r e,OldUnit.unit (le_antisymm (bounded e od np _) u.1),
    OldUnit.unit (le_antisymm (bounded ((neg_sq _).trans e) od np _) u.2),one_mul] at t
  exact lt_irrefl _ t

omit [(Xcurve r D).IsElliptic] in
theorem opposite {a b : C} (i : V (a-b) = 1) (l : V a < 1) : V b = 1 := by
  rw [← sub_sub_cancel a b,Valuation.map_sub_eq_of_lt_right _ (by rw [i]; exact l),i]

omit [(Xcurve r D).IsElliptic] in
include e od np away in
theorem free_label (d : ¬p ∣ r.W.natAbs) (i : ‖ζ‖ < 1) : V U' = 1 := by
  apply opposite (a := U)
  · rw [label_gap e od np away,factor_unit d,one_pow]
  rw [label_value e od np away]
  exact pow_lt_one₀ zero_le (OldUnit.small i) (by decide)

end OldRows
end
end CasselsRelations.Arith
