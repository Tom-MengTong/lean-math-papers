module

public import CasselsArithmetic.TwistOld
public import CasselsArithmetic.TwistSquare

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {m : ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D) (b : Aligned o L f B)
    (e : B = D*m)

include c v a b e
set_option maxHeartbeats 1200000 in
theorem away {p : ℕ} [Fact p.Prime] (odd : 2 < p) (u : ¬p ∣ m)
    (pos : 0 < m) (t : m ≡ 1 [MOD 40]) (fixed : m ≡ 1 [MOD D])
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]) : Compatible h k hg τ := by
  by_cases np : p = 5
  · subst p
    exact on_line h k hg τ (five_image h c ((a.admissible.2.2.of_dvd o.dvd).trans o.class40))
      (five_image k c ((b.admissible.2.2.of_dvd o.dvd).trans o.class40))
      (mark_of_square h k hg e τ (fixed_square odd (t.of_dvd (by decide))))
  have pr := (Fact.out : p.Prime)
  by_cases sq5 : IsSquare (5:ZMod p)
  case neg =>
    refine on_line h k hg τ (inert_image h c a v odd sq5) (inert_image k c b v odd sq5) ?_
    rw [compare_mark h k hg τ e]
    have ns : ¬IsSquare (5:ℚ_[p]) := by
      simpa using (nonsquare_int (a := 5) odd (by simpa using sq5)).2
    apply (upstairs (by rw [← map_pow,hg,map_ofNat]) ns _).mpr
    exact inert_line odd sq5 ⟨1,by rw [nat_norm (pr.coprime_iff_not_dvd.mpr u),norm_one,one_pow]⟩
  have five : (5:ZMod p) ≠ 0 := by
    simpa using nz pr ((Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr np)
  obtain ⟨z,hz⟩ : IsSquare (5:ℚ_[p]) := by
    have j := (unit_square odd (u := 5) (by rw [map_ofNat];exact five)).mpr (by rw [map_ofNat];exact sq5)
    rwa [show ((5:ℤ_[p]):ℚ_[p]) = 5 by simpa using PadicInt.coe_natCast (p := p) 5] at j
  have j : z^2 = 5 := (sq z).trans hz.symm
  intro x
  by_cases dv : p ∣ D
  · obtain ⟨i,t⟩ := (a.split p pr).mp ⟨dv,nb_zero.mpr (by simpa using sq5)⟩
    obtain ⟨_,s⟩ := from_aligned a
    have hp : 5 < p := t ▸ s.large i
    have d : p ∣ B := e ▸ dvd_mul_of_dvd_left dv _
    rw [divisor_plane k j hp b.admissible.2.1 d (avoid_old b v d),
      divisor_plane h j hp a.admissible.2.1 dv (avoid_old a v dv),carry_second,fstRead,carry_first]
    exact scale_plane e (fixed_square odd (fixed.of_dvd dv)) pos _ _ _
  have d : ¬p ∣ B := by rw [e,pr.dvd_mul];exact not_or.mpr ⟨dv,u⟩
  rw [unit_plane j odd np d c b v k,unit_plane j odd np dv c a v h,carry_second,fstRead,carry_first]

omit v in
theorem dyadic (t : m ≡ 1 [MOD 40])
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[2]) : Compatible h k hg τ := by
  have w : m ≡ 1 [MOD 8] := t.of_dvd (by decide)
  have sq : IsSquare (m:ℚ_[2]) := by
    have u : (m:ℤ) ≡ 1 [ZMOD 8] := by exact_mod_cast w
    simpa using square_eight u
  exact at_two h k hg e c ((a.admissible.2.2.of_dvd o.dvd).trans o.class40)
    ((b.admissible.2.2.of_dvd o.dvd).trans o.class40) sq τ

end Twist
end
end CasselsRelations.Arith
