module

public import CasselsArithmetic.LocalEightFirst

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LocalEight
open Mixed
open Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (ev : Even (Fintype.card I)) {a : ℤ} (j : (∏ i, (b i).N) = a^2)

variable {p : ℕ} [pp : Fact p.Prime]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {s t : AbsoluteGaloisGroup ℚ_[p]} (odd : 2 < p) (n : ¬p ∣ 5)
    (k : ResiduePair.Tame (p := p) s) (l : ResiduePair.Generator (p := p) t)
    (m : Squarefree D) (u : p ∣ D)
local notation "K" => ℚ_[p]
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)
local notation "ref₄" => localize τ (rows h h hg)
local notation "B" => sumGap h hg w M L

local notation "σ₀" => absoluteGaloisGroupMap τ s
local notation "σ₁" => absoluteGaloisGroupMap τ t
local notation "T₀" => T r D
local notation "P" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "into" => ZMod.toRatAddCircle 2

variable {J : Type} [Fintype J] {o : Old J}
    (c : ∀ i, Certified (b i) o.d) (v : ∀ i, covered o (b i))
    (fresh : ∀ j, p.Coprime (o.p j)) (sq' : IsSquare (5:ℚ_[p]))

def N (o : Old J) (b : I → Row) (i : J) := ∑ j, Trace.M (o.p i) (b j)
def W (o : Old J) (b : I → Row) (i : J) := ∑ j, Trace.W (o.p i) (b j)
def linear (o : Old J) (a : J → F) (p : ℕ) := ∑ i, a i * nb p (o.p i)
def signo (b : I → Row) (d : Row → ℤ) := UpperEntry.negative (∏ j, d (b j))
def right (o : Old J) (b : I → Row) (p : ℕ) :=
  signo b Row.W * eps p + linear o (W o b) p
def left (o : Old J) (b : I → Row) (p : ℕ) :=
  signo b Row.N * eps p + linear o (N o b) p

omit [Fintype I] in
include c v fresh in
theorem coprime (i : I) : (¬ p ∣ (b i).N.natAbs) ∧ ¬ p ∣ (b i).W.natAbs := by
  have u : ∀ j, o.p j ≠ p := fun j t =>
    pp.out.coprime_iff_not_dvd.mp (fresh j) (by rw [t])
  refine ⟨fun d => ?_,fun d => ?_⟩
  · obtain ⟨j',t⟩ := Trace.exists_old o pp.out ((c i).atN p pp.out d).1 (v i p pp.out (.inr d))
    exact u j' t
  obtain ⟨j',t⟩ := Trace.exists_old o pp.out ((c i).atW p pp.out d).1 (v i p pp.out (.inl d))
  exact u j' t

include c v fresh odd sq' ev l
theorem left_read : x₂ (B σ₁ T₀) = left o b p :=
  UpperEntry.lower_read h hg w M L ev c v
    (fun i => ResiduePair.prime_read τ l odd (fresh i))
    (UpperEntry.neg_read τ odd l) (fixed hg τ sq' t)

include j in
theorem middle_read : x₁ (B σ₁ T₀) = linear o (Trace.H o b) p :=
  Trace.read_diag hg c v j (fixed hg τ sq' t)
    (fun i => ResiduePair.prime_read τ l odd (fresh i)) (on_split h hg w M L ev (fixed hg τ sq' t)).2

include j in
theorem right_read : x₁ (B σ₁ P) + x₁ (B σ₁ T₀) = right o b p :=
  UpperEntry.upper_read h hg w M L ev j c v
    (fun i => ResiduePair.prime_read τ l odd (fresh i))
    (UpperEntry.neg_read τ odd l) (fixed hg τ sq' t)

end LocalEight
end
end CasselsRelations.Arith
