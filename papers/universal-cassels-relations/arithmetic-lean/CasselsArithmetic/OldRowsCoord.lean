module

public import CasselsArithmetic.OldRowsEffect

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

variable {r' : Row} [(Xcurve r' D).IsElliptic] (h' : Good r' D)
local notation "ι'" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r' D) τ 2
local notation "m" => localize τ (rows h h' hg)

theorem across (v : B) : (m).two (π v) = ι' ((rows h h' hg).two v) := by
  rw [local_two,atMap_base]

theorem first (v : B) : ResiduePair.bit ((Xcurve r' D)⁄K)
    (ι' (globalLabel h' hg)) ((m).two (π v)) = a₁ v := by
  rw [across,LocalEight.transport,ResiduePair.bit_test (Pnz h' hg)]
  exact test_preserved (rows h h' hg) _ _ (acrossP h h' hg) v

theorem second (v : B) : ResiduePair.bit ((Xcurve r' D)⁄K)
    (ι' (T r' D)) ((m).two (π v)) = a₂ v := by
  rw [across,LocalEight.transport,ResiduePair.bit_test (Tnz r' D)]
  exact test_preserved (rows h h' hg) _ _ (acrossT h h' hg) v

theorem third (v : B) : ResiduePair.bit ((Xcurve r' D)⁄K)
    (ι' (globalLabel h' (opposite_label hg))) ((m).two (π v)) = a₁ v + a₂ v := by
  rw [flip_P h' hg,map_add,map_add,AddMonoidHom.add_apply,second,first,add_comm]

theorem marked (v w : B) (u : K) :
    amount h' hg τ ((m).two (π v)) ((m).two (π w)) u =
      Blocks42.old (Trace.parity p r'.W) (Trace.side (-u) r') (Trace.side u r')
        (a₁ v) (a₂ v) (a₁ w) (a₂ w) := by
  simp only [amount,second,first,third,Blocks42.old]

end OldRows
end
end CasselsRelations.Arith
