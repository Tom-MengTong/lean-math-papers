module

public import CasselsArithmetic.DyadicImage
public import CasselsArithmetic.TwelveTransport
public import CasselsArithmetic.OddComparison

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]

theorem dyadic_compatible {r s : Row} {D d : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
    (c : Certified r d) (b : Certified s d) (m : D ≡ 13 [MOD 40])
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R) : Compatible h k hg τ := by
  obtain ⟨y,P⟩ := has_twelve c m
  obtain ⟨z,Q⟩ := has_twelve b m
  intro x
  have eq := dyadic_image k b m Q (carry h k hg τ x)
  have ee := dyadic_image h c m P x
  dsimp only at eq ee
  rw [eq,ee]
  rw [← carry_mark h k hg τ,← carry_twelve h k hg τ c b m P Q,
    ← map_add,← map_zero (carry h k hg τ)]
  simp only [(carry_bijective h k hg τ).injective.eq_iff]

variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}
  (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
  (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s)
include a c b v w

theorem all_compatible (τ : Places) (i : Place) : Compatible (K := Loc i) h k hg (τ i) := by
  cases i with
  | real => exact real_compatible h k hg (τ .real)
  | finite p hp =>
    by_cases q : p = 2
    · subst p
      exact dyadic_compatible h k hg c b ((a.admissible.2.2.of_dvd o.dvd).trans o.class40)
        (τ (.finite 2 hp))
    let _ : Fact p.Prime := ⟨hp⟩
    exact odd_compatible h k hg a c b v w (p:=p) (lt_of_le_of_ne hp.two_le (Ne.symm q))
      (τ (.finite p hp))

theorem transport_selmer (τ : Places)
    (x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)) :
    explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology x ∈
      (Xcurve s D).selmerGroup (L := Loc) τ 2 ↔
    x ∈ (Xcurve r D).selmerGroup (L := Loc) τ 2 := by
  rw [(Xcurve s D).mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ (two_unit ℚ),
      (Xcurve r D).mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ (two_unit ℚ)]
  apply forall_congr'
  intro i
  rw [← restrict_natural]
  exact all_compatible h k hg a c b v w τ i _

end
end CasselsRelations.Arith
