module

public import CasselsArithmetic.LocalEightBasis
public import CasselsArithmetic.LocalEightValue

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
local notation "f" => localize τ (rows h h hg)
local notation "B" => sumGap h hg w M L

local notation "σ₀" => absoluteGaloisGroupMap τ s
local notation "σ₁" => absoluteGaloisGroupMap τ t
local notation "T₀" => T r D
local notation "P" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "into" => ZMod.toRatAddCircle 2

theorem two_small {q : ℕ} (e : 2 < q) : ¬ q ∣ 2 := fun d =>
  (not_le.mpr e) (Nat.le_of_dvd (by decide) d)

include hg in
theorem fixed (sq : IsSquare (5:K)) (v : H) :
    absoluteGaloisGroupMap τ v g = g := by
  obtain ⟨z,d⟩ := sq
  have q : (τ g)^2 = (algebraMap K (SeparableClosure K) z)^2 := by
    rw [← map_pow,hg,← map_pow,pow_two,← d,map_ofNat,map_ofNat]
  apply τ.injective
  erw [absoluteGaloisGroupMap_commutes τ v g]
  change v (τ g) = τ g
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e|e <;> rw [e] <;> simp

include τ h hg in
theorem split (sq : IsSquare (5:K)) : ResiduePair.Split X := by
  intro v z
  obtain ⟨a,rfl⟩ := (atTwo τ (Xcurve r D)).surjective z
  exact ((Xcurve r D).torsionCoeffBaseChange_smul τ 2 v a).symm.trans
    (congrArg π (fixed_actions h hg (absoluteGaloisGroupMap τ v) (fixed hg τ sq v) a))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
include odd n k l m u in
theorem split_value (sq : IsSquare (5:K)) {x y : Z} {c : I → Br K}
    (known : Known h hg w τ x y c)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    {z v : U} (zs : x.val s = π z) (vs : y.val s = π v)
    (e : B σ₀ z = 0) :
    invMap K (∑ i, c i) = into (ResiduePair.bit (Xcurve r D) (B σ₁ z) v) := by
  obtain ⟨d,rd,eq⟩ := value h hg w M L τ s (negate τ odd n k hg m u h)
    (padic_index _ _ (two_small odd)) known hx zs
  have sp := split h hg τ sq
  have Zs : d.val s = 0 := (rd s).trans ((congrArg π e).trans (map_zero π))
  have iso := ResiduePair.isotropic h hg τ (two_small odd) n
  rw [eq,ResiduePair.invariant sp iso k l d y (k.plane sp d Zs),rd,vs,transport]

end LocalEight
end
end CasselsRelations.Arith
