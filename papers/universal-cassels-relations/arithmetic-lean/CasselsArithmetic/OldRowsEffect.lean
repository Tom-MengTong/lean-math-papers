module

public import CasselsArithmetic.OldRowsSide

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

def amount (v w : (Y).TorsionCoeff 2) (u : K) :=
  Trace.parity p r.W * x₂ v * x₂ w + Trace.side (-u) r * x₁ v * x₁ w +
    Trace.side u r * x₃ v * x₃ w

set_option maxHeartbeats 1400000 in
include od np away c l e k j in
theorem contribution {A : WeierstrassCurve K} [A.IsElliptic] (m : Mark A Y)
    (a : Full Y) {x : Z1 G (A.TorsionCoeff 2)} (v : x.val s = 0) (y : A.TorsionCoeff 2) :
    Effect m s x y (amount h hg τ (m.two (x.val t)) (m.two y) u) := by
  have sp := LocalEight.split h hg τ (show IsSquare (5:K) from ⟨u,by rw [← sq,e]⟩)
  unfold amount
  by_cases n : p ∣ r.N.natAbs
  · have f := disjoint c n
    rw [Trace.zero_of_coprime pp.out (pp.out.coprime_iff_not_dvd.mpr f),zero_mul,zero_mul,
      zero_add]
    rcases choice e od np n with b|b
    · rw [single e od np away f b,zero_mul,zero_mul,zero_add]
      exact effect_of_collision (at_N h hg τ e l od np away f b).some od k j a sp v
    have b' := single e' od np away f b
    rw [neg_neg] at b'
    rw [b',zero_mul,zero_mul,add_zero]
    have q := (at_N h (opposite_label hg) τ e' (flip τ l) od np away f b).some
    have eq : globalLabel h (opposite_label (opposite_label hg)) = P := by
      rw [flip_P h (opposite_label hg),flip_P h hg,← add_assoc,two_zero,zero_add]
    rw [eq] at q
    exact effect_of_collision q od k j a sp v
  obtain ⟨a₁,a₂⟩ := neither e od np n
  rw [a₁,a₂,zero_mul,zero_mul,zero_mul,zero_mul,add_zero,add_zero]
  by_cases w : p ∣ r.W.natAbs
  · rw [← Trace.padic]
    exact effect_of_collision (at_W h hg τ e l od np away c w).some od k j a sp v
  have f : ¬p ∣ 5 := fun u => np ((Nat.prime_dvd_prime_iff_eq pp.out (by decide)).mp u)
  obtain ⟨_,_⟩ := ResiduePair.good (LocalEight.two_small od) f w n away
  rw [Trace.zero_of_coprime pp.out (pp.out.coprime_iff_not_dvd.mpr w),zero_mul,zero_mul]
  exact effect_of_good od k

end OldRows
end
end CasselsRelations.Arith
