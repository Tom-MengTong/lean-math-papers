module

public import CasselsArithmetic.OldUnitEffect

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
    {u : ℚ_[p]}
local notation "X" => Xcurve r D
local notation "Y" => ((Xcurve r D)⁄K)
local notation "T₀" => T r D
local notation "P" => globalLabel h hg
local notation "P'" => globalLabel h (opposite_label hg)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2

def origin : OldUnit.Root (π (T r D)) where
  e := 0
  ns := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff];simp [Xcurve,model]
  dy := by simp [evalEval_polynomialY,Xcurve,model]
  coord := by
    rw [(Xcurve r D).coe_torsionCoeffBaseChange τ,axis_point]
    erw [(Xcurve r D).pointCoeffBaseChange_pointCoeffEquiv_some τ]
    apply congrArg ((Xcurve r D)⁄K).pointCoeffEquiv
    erw [Point.some.injEq,map_zero]
    exact ⟨rfl,rfl⟩
  fixed := fun σ => map_zero σ

def other (e : u^2 = 5) (l : τ g = ι u) : OldUnit.Root (π P) where
  e := ι (targetX r D u)
  ns := by
    have b := congrArg ι (target_root r D u e)
    simp only [map_add,map_mul,map_pow,map_zero] at b
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    simp only [Xcurve,model]
    simp [map_ofNat] at b ⊢
    linear_combination -(ι (targetX r D u))*b
  dy := by simp [evalEval_polynomialY,Xcurve,model]
  coord := by
    rw [(Xcurve r D).coe_torsionCoeffBaseChange τ]
    change (Xcurve r D).pointCoeffBaseChange τ ((Xcurve r D).pointCoeffEquiv (pointAt (target_root r D g hg))) = _
    unfold pointAt
    erw [(Xcurve r D).pointCoeffBaseChange_pointCoeffEquiv_some τ]
    apply congrArg ((Xcurve r D)⁄K).pointCoeffEquiv
    erw [Point.some.injEq,map_zero]
    refine ⟨?_,rfl⟩
    change τ (targetX r D g) = ι (targetX r D u)
    simp only [targetX,map_add,map_mul,map_ratCast,map_intCast,map_natCast,map_pow,map_ofNat,l]
  fixed := fun σ => σ.commutes _

end OldRows
end
end CasselsRelations.Arith
