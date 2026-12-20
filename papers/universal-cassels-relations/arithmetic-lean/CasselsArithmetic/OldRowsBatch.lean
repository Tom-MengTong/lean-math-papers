module

public import CasselsArithmetic.OldRowsCoord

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

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (cw : ∀ i, Certified (b i) d)
    (ev : Even (Fintype.card I))
local notation "into" => ZMod.toRatAddCircle 2

theorem even_reference (ev : Even (Fintype.card I)) (v : I → F) (a : F) :
    ∑ i, into (v i + a) = into (∑ i, v i) := by
  rw [← map_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ]
  obtain ⟨m,e⟩ := ev
  rw [e,add_smul,twice,add_zero]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
include od np away e l k j c cw ev in
theorem batch (a : Full Y) (a' : ∀ i, Full ((Xcurve (b i) D)⁄K)) {x y : Z₀}
    {v : I → Br K} (known : LocalEight.Known h hg w τ x y v)
    (f : ∀ σ ∈ inert K, x.val σ = 0) (f' : ∀ σ ∈ inert K, y.val σ = 0)
    {z z' : B} (xz : x.val t = π z) (yz : y.val t = π z') :
    ∑ i, invMap K (v i) = into (Blocks42.old
      (∑ i, Trace.W p (b i)) (∑ i, Trace.side (-u) (b i)) (∑ i, Trace.side u (b i))
      (a₁ z) (a₂ z) (a₁ z') (a₂ z')) := by
  let b₀ (r : Row) := Blocks42.old (Trace.parity p r.W)
    (Trace.side (-u) r) (Trace.side u r) (a₁ z) (a₂ z) (a₁ z') (a₂ z')
  have s₀ := LocalEight.split h hg τ (show IsSquare (5:K) from ⟨u,by rw [← sq,e]⟩)
  have n5 : ¬p ∣ 5 := fun d => np ((Nat.prime_dvd_prime_iff_eq pp.out (by decide)).mp d)
  have i₀ := ResiduePair.isotropic h hg τ (LocalEight.two_small od) n5
  have m := contribution h hg τ e l od np away c k j (localize τ (rows h h hg)) a
    (f s k.1) (y.val t)
  have t₀ (i : I) : invMap K (v i) = into (b₀ (b i) + b₀ r) := by
    have q := contribution (w i) hg τ e l od np away (cw i) k j
      (localize τ (rows h (w i) hg)) (a' i) (f s k.1) (y.val t)
    have g := relative s₀ i₀ k j f' (known.2 i).2 m q
    rwa [xz,yz,marked,marked] at g
  simp only [t₀]
  rw [even_reference ev (fun i => b₀ (b i))]
  simp only [b₀,Blocks42.old,Trace.W,Finset.sum_add_distrib,Finset.sum_mul]

end OldRows
end
end CasselsRelations.Arith
