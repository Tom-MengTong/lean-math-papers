module

public import CasselsArithmetic.OldRowsLabels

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

omit [(Xcurve r D).IsElliptic] in
theorem root_product (r : Row) (D : ℕ) (e : u^2 = 5) :
    targetX r D u * targetX r D (-u) = (coeffT r D : K) := by
  have m := target_root r D u e
  push_cast at m
  unfold targetX at *
  linear_combination -m

include e in
theorem slope_zero :
    (origin (r := r) (D := D) τ).slope = ι (targetX r D u)*ι (targetX r D (-u)) := by
  rw [← map_mul,root_product r D e]
  simp [OldUnit.Root.slope,origin,evalEval_polynomialX,Xcurve,model,map_ofNat]

theorem slope_label :
    (other h hg τ e l).slope = ι (targetX r D u) * (ι (targetX r D u) - ι (targetX r D (-u))) := by
  change -(Y⁄C).toAffine.polynomialX.evalEval (ι (targetX r D u)) 0 = _
  have m := congrArg ι (root_product r D e)
  have b : ι (targetX r D u) + ι (targetX r D (-u)) = 2 * (coeffA r D:C) := by
    simp only [targetX,map_add,map_mul,map_ratCast,map_natCast,map_pow,map_ofNat,map_neg];ring
  rw [map_ratCast,map_mul] at m
  simp [evalEval_polynomialX,Xcurve,model,map_ofNat]
  linear_combination -m + 2*(ι (targetX r D u))*b

include h hg in
theorem vertices (w : (Y).TorsionCoeff 2) :
    w = 0 ∨ w = π T₀ ∨ w = π P ∨ w = π P' := by
  obtain ⟨z,rfl⟩ := (atTwo τ (Xcurve r D)).surjective w
  have n : T₀ + P = P' := by rw [← sum_axes h hg,add_right_comm,two_zero,zero_add]
  change π z = 0 ∨ π z = π T₀ ∨ π z = π P ∨ π z = π P'
  rcases span_axes h hg z with rfl|rfl|rfl|rfl <;> simp [n]

end OldRows
end
end CasselsRelations.Arith
