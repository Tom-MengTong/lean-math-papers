module

public import CasselsArithmetic.LocalEightNonSplit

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

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
include M L k odd n m u

theorem moving_zero {x y : Z} {C : I → Br K} (known : Known h hg w τ x y C)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    (e : x.val s = 0) : ∑ i, C i = 0 := by
  obtain ⟨d,rd,q⟩ := value h hg w M L τ s (negate τ odd n k hg m u h)
    (padic_index _ _ (two_small odd)) known hx (e.trans (map_zero π).symm)
  have z : d = 0 := by
    apply Subtype.ext
    funext σ
    rw [rd,map_zero,map_zero]
    rfl
  simp [q,z]

include ev j in
theorem moving_inert (ns : ¬IsSquare (5:K)) (p₀ : Trace.InField b 1)
    {x y : Z} {C : I → Br K} (known : Known h hg w τ x y C)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range) : ∑ i, C i = 0 := by
  obtain ⟨z,zs⟩ := (atTwo τ (Xcurve r D)).surjective (x.val s)
  have i : x.val s = π z := zs.symm
  have g' := negate τ odd n k hg m u h
  have idx := padic_index (Xcurve r D) p (two_small odd)
  have eq := invariant_line h hg τ ns (z := z) (by
    rw [← i]
    exact fixed_tame s g' idx x hx)
  obtain ⟨d,rd,q⟩ := value h hg w M L τ s g' idx known hx i
  rw [q,zero_class h hg w M L ev j τ p₀ eq d rd,map_zero]
  rfl

end LocalEight
end
end CasselsRelations.Arith
