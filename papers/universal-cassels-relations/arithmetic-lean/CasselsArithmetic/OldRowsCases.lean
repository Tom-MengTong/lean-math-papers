module

public import CasselsArithmetic.OldRowsSeparation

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
local notation "e'" => (Eq.trans (neg_sq u) e)
include l in
theorem flip : τ (-g) = ι (-u) := by rw [map_neg,l,map_neg]

include e od np away h hg l c in
theorem at_W (m : p ∣ r.W.natAbs) : Nonempty (Collision (π T₀) (r.W:K)) := by
  have free : ¬p ∣ r.N.natAbs := fun j => disjoint c j m
  have a : V U = 1 := by rw [label_value e od np away,OldUnit.unit (clear e od np free),one_pow]
  have b : V U' = 1 := by rw [label_value e' od np away,OldUnit.unit (clear e' od np free),one_pow]
  have q : (r.W:K) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.w
  refine ⟨⟨origin τ,q,factor_small m,?_⟩⟩
  intro w y
  rcases vertices h hg τ w with rfl|rfl|rfl|rfl
  · simp at y
  · rw [ResiduePair.self] at y;exact (zero_ne_one y).elim
  · refine ⟨other h hg τ e l,?_,?_⟩
    · change V (U-0) = 1
      rwa [sub_zero]
    rw [slope_label,map_mul,a,one_mul,label_gap e od np away]
  refine ⟨other h (opposite_label hg) τ e' (flip τ l),?_,?_⟩
  · change V (U'-0) = 1
    rwa [sub_zero]
  rw [slope_label,map_mul,b,one_mul,label_gap e' od np away]

include e od np away h hg l in
theorem at_N (d : ¬ p ∣ r.W.natAbs) (m : ‖ζ‖ < 1) :
    Nonempty (Collision (π P') ζ) := by
  have b := free_label e od np away d m
  have a := label_value e od np away r
  have j : V (U-U') = 1 := by rw [label_gap e od np away,factor_unit d,one_pow]
  refine ⟨⟨other h (opposite_label hg) τ e' (flip τ l),
    Trace.row_ne (Int.natAbs_ne_zero.mp h.n) e,OldUnit.small m,?_⟩⟩
  intro w y
  rcases vertices h hg τ w with rfl|rfl|rfl|rfl
  · simp at y
  · refine ⟨origin τ,?_,?_⟩
    · change V (0-U') = 1
      rw [zero_sub,Valuation.map_neg,b]
    rw [slope_zero τ e,map_mul,b,mul_one,a]
  · refine ⟨other h hg τ e l,j,?_⟩
    rw [slope_label,map_mul,a,j,mul_one]
  rw [ResiduePair.self] at y
  exact (zero_ne_one y).elim

end OldRows
end
end CasselsRelations.Arith
