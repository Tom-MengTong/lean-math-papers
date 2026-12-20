module

public import CasselsArithmetic.GapClass

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}
  (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
  (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s)
include a c b v w

/-- All odd completions, both at and away from the twisting primes.
This compares full images on H¹, with the same global four-torsion match. -/
theorem odd_compatible {p : ℕ} [Fact p.Prime] (odd : 2 < p)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]) : Compatible (K := ℚ_[p]) h k hg ι := by
  by_cases np : p = 5
  · subst p
    exact five_compatible h k hg c b ((a.admissible.2.2.of_dvd o.dvd).trans o.class40) ι
  by_cases sq5 : IsSquare (5:ZMod p)
  case neg => exact inert_compatible h k hg a c b v w odd sq5 ι
  have pr := (Fact.out : p.Prime)
  have five : (5:ZMod p) ≠ 0 := by
    simpa using nz pr ((Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr np)
  have j : IsSquare (5:ℚ_[p]) := by
    have m := (unit_square odd (u := 5) (by rw [map_ofNat];exact five)).mpr (by rw [map_ofNat];exact sq5)
    rwa [show ((5:ℤ_[p]):ℚ_[p]) = 5 by simpa using PadicInt.coe_natCast (p := p) 5] at m
  by_cases dv : p ∣ D
  · obtain ⟨i,t⟩ := (a.split p pr).mp ⟨dv,nb_zero.mpr (by simpa using sq5)⟩
    obtain ⟨_,s⟩ := from_aligned a
    have hp : 5 < p := t ▸ s.large i
    exact divisor_compatible h k hg ι hp a.admissible.2.1 dv (avoid_old a v dv) (avoid_old a w dv) j
  obtain ⟨u,hu⟩ := j
  have e : u^2 = 5 := (sq u).trans hu.symm
  intro z
  rw [unit_plane e odd np dv b a w k,unit_plane e odd np dv c a v h,carry_second,fstRead,carry_first]
end
end CasselsRelations.Arith
