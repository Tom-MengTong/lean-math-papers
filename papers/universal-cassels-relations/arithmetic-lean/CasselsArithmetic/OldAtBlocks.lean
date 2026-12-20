module

public import CasselsArithmetic.OldAtFull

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

variable {x y : Z1 (AbsoluteGaloisGroup ℚ_[p]) (((Xcurve r D)⁄ℚ_[p]).TorsionCoeff 2)}
    {v : I → Br ℚ_[p]} (known : LocalEight.Known h hg w τ x y v)
    (hx : H1pi _ _ x ∈ (((Xcurve r D)⁄ℚ_[p]).kummerMap 2 (two_unit ℚ_[p])).range)
    (hy : H1pi _ _ y ∈ (((Xcurve r D)⁄ℚ_[p]).kummerMap 2 (two_unit ℚ_[p])).range)
    {z z' : (Xcurve r D).TorsionCoeff 2}
    (xz : x.val t = (Xcurve r D).torsionCoeffBaseChange τ 2 z)
    (yz : y.val t = (Xcurve r D).torsionCoeffBaseChange τ 2 z')
    {a : ℤ} (d : (∏ i, (b i).N) = a^2)

omit [∀ i, (Xcurve (b i) D).IsElliptic] in
include cw in
theorem add_sides (e : u^2 = 5) :
    (∑ i, Trace.side (-u) (b i)) + (∑ i, Trace.side u (b i)) =
    ∑ i, Trace.M p (b i) := by
  rw [add_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Trace.sides (Int.natAbs_ne_zero.mp (cw i).n_ne) e

omit [∀ i, (Xcurve (b i) D).IsElliptic] in
include cw np d in
theorem same (e : u^2 = 5) :
    (∑ i, Trace.side u (b i)) = ∑ i, Trace.orient p (b i) := by
  obtain ⟨s⟩ := Trace.make cw d
  exact (s.read_local (fun i => Int.natAbs_ne_zero.mp (cw i).n_ne) e).symm.trans (s.orient cw np)

include od np away al c cv cw cv' k j ev sq' known hx hy xz yz

theorem kk (a : a₂ z = 0) (b' : a₂ z' = 0) :
    invMap K (∑ i, v i) = into ((∑ i, Trace.M p (b i)) * (a₁ z * a₁ z')) := by
  obtain ⟨u,e,m⟩ := batch h hg τ od np away c k j w cw ev cv cv' al sq' known hx hy xz yz
  rw [m,Blocks42.old,a,b',← add_sides cw e]
  simp [mul_assoc,add_mul]

include d
theorem kh (a : a₂ z = 0) :
    invMap K (∑ i, v i) = into ((∑ i, Trace.orient p (b i)) * (a₁ z * a₂ z')) := by
  obtain ⟨u,e,m⟩ := batch h hg τ od np away c k j w cw ev cv cv' al sq' known hx hy xz yz
  rw [m,Blocks42.old,a,same np cw d e,same np cw d ((neg_sq u).trans e)]
  simp [mul_add,mul_assoc,← add_assoc,twice]

theorem hh (zero : (∑ i, Trace.orient p (b i)) = 0) :
    invMap K (∑ i, v i) = into ((∑ i, Trace.W p (b i)) * (a₂ z * a₂ z')) := by
  obtain ⟨u,e,m⟩ := batch h hg τ od np away c k j w cw ev cv cv' al sq' known hx hy xz yz
  rw [m,Blocks42.old,same np cw d e,same np cw d ((neg_sq u).trans e),zero]
  simp [mul_assoc]

end OldAt
end
end CasselsRelations.Arith
