module

public import CasselsArithmetic.Transport
public import CasselsArithmetic.FiveImage
public import CasselsArithmetic.InertImage

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {r s : Row} {D : ℕ} {g : Closure}
variable [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
variable (h : Good r D) (k : Good s D) (hg : g^2 = 5)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

abbrev carry (h : Good r D) (k : Good s D) (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :=
  explicitCoeff1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2) (atMap (K := K) τ (matchTwo h k hg)) continuous_of_discreteTopology

def Compatible (h : Good r D) (k : Good s D) (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) : Prop :=
  ∀ z, carry h k hg τ z ∈ (ordMap (Xcurve s D) K).range ↔
    z ∈ (ordMap (Xcurve r D) K).range

omit [DecidableEq K] in
theorem carry_bijective : Function.Bijective (carry h k hg τ) :=
  explicitCoeff1_bijective _ _ (atMap_bij (K := K) τ _ (matchTwo_bijective h k hg))

omit [(Xcurve s D).IsElliptic] in
theorem mark_res :
    (Xcurve r D).torsionRes τ 2 ((Xcurve r D).kummerMap 2 (two_unit ℚ) (rationalT r D)) =
      ordMap (Xcurve r D) K (localT (-2*coeffA r D) (coeffT r D) K) := by
  rw [(Xcurve r D).torsionRes_kummerMap τ]
  apply congrArg (ordMap (Xcurve r D) K)
  rw [rationalT,Affine.pointMap_some]
  erw [localT,Point.some.injEq,map_zero]
  exact ⟨rfl,rfl⟩

theorem carry_mark :
    carry h k hg τ (ordMap (Xcurve r D) K (localT (-2*coeffA r D) (coeffT r D) K)) =
      ordMap (Xcurve s D) K (localT (-2*coeffA s D) (coeffT s D) K) := by
  rw [← mark_res τ,← mark_res τ,carry,restrict_natural,common_kummer]

def OnlyMark (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic]
    (K : Type) [Field K] [CharZero K] [DecidableEq K] : Prop :=
  ∀ z, z ∈ (ordMap (Xcurve r D) K).range ↔
      z = 0 ∨ z = ordMap (Xcurve r D) K (localT (-2*coeffA r D) (coeffT r D) K)

theorem compare_marks (m : OnlyMark r D K) (n : OnlyMark s D K) :
    Compatible h k hg τ := by
  intro z
  rw [n,m,← carry_mark h k hg τ,(carry_bijective h k hg τ).injective.eq_iff,
    ← map_zero (carry h k hg τ),(carry_bijective h k hg τ).injective.eq_iff]

theorem five_compatible {d : ℕ} (c : Certified r d) (b : Certified s d)
    (m : D ≡ 13 [MOD 40]) (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[5]) :
    Compatible h k hg ι := compare_marks h k hg ι (five_image h c m) (five_image k b m)

theorem inert_compatible {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {n : ℕ}
    {o : Old I} {L : Tail n I} {f : Site n I → ℕ} (a : Aligned o L f D)
    (c : Certified r o.d) (b : Certified s o.d) (e : covered o r) (d : covered o s)
    (odd : 2 < p) (ns : ¬IsSquare (5:ZMod p))
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]) :
    Compatible h k hg ι := compare_marks h k hg ι (inert_image h c a e odd ns)
      (inert_image k b a d odd ns)
end
end CasselsRelations.Arith
