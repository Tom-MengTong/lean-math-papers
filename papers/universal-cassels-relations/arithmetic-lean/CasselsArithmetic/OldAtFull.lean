module

public import CasselsArithmetic.OldRowsBatch

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldAt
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

variable {J : Type} [Fintype J] {o : Old J} (c : Certified r o.d)
    {s t : AbsoluteGaloisGroup ℚ_[p]} (k : ResiduePair.Tame (p := p) s)
    (j : ResiduePair.Generator (p := p) t)
local notation "x₁" => fun w => ResiduePair.bit Y (π P) w
local notation "x₂" => fun w => ResiduePair.bit Y (π T₀) w
local notation "x₃" => fun w => ResiduePair.bit Y (π P') w
local notation "e'" => (Eq.trans (neg_sq u) e)

local notation "a₁" => test (Pnz h hg)
local notation "a₂" => test (Tnz r D)
local notation "B" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "C₀" => WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2
local notation "Z₀" => Z1 (AbsoluteGaloisGroup K) C₀

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (cw : ∀ i, Certified (b i) o.d)
    (ev : Even (Fintype.card I))
local notation "into" => ZMod.toRatAddCircle 2

variable (cv : covered o r) (cv' : ∀ i, covered o (b i)) (al : Admissible o D)
    (sq' : IsSquare (5:ℚ_[p]))
local notation "Λ" => LocalEight.Known h hg w τ

include e od np away al h c cv in
theorem full : Full Y := by
  exact full_of_tests marked_smooth marked_y (root_smooth (target_root r D u e)) (label_y _)
    (h.roots_ne e).2.symm od (unit_plane_admissible e od np away c al cv h)

set_option maxHeartbeats 1800000 in
include od np away al h hg c cv cw cv' k j ev sq' in
theorem batch {x y : Z₀} {v : I → Br K} (known : Λ x y v)
    (hx : H1pi _ _ x ∈ ((Y).kummerMap 2 (two_unit K)).range)
    (hy : H1pi _ _ y ∈ ((Y).kummerMap 2 (two_unit K)).range)
    {z z' : B} (xz : x.val t = π z) (yz : y.val t = π z') :
    ∃ u : K, u^2 = 5 ∧ invMap K (∑ i, v i) = into (Blocks42.old
      (∑ i, Trace.W p (b i)) (∑ i, Trace.side (-u) (b i)) (∑ i, Trace.side u (b i))
      (a₁ z) (a₂ z) (a₁ z') (a₂ z')) := by
  obtain ⟨u,t₁,t₂⟩ := LocalEight.integral_label hg τ sq'
  have e := Trace.coe_sq t₁
  have a := full h e od np away c cv al
  refine ⟨u,e,?_⟩
  rw [map_sum]
  exact OldRows.batch h hg τ e t₂ od np away c k j w cw ev a
    (fun i => full (w i) e od np away (cw i) (cv' i) al) known
    ((a x).mp hx) ((a y).mp hy) xz yz

end OldAt
end
end CasselsRelations.Arith
