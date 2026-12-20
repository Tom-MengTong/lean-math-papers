module

public import CasselsArithmetic.TwistMark
public import CasselsArithmetic.TwistDyadic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (e : B = D*m)
local notation "R" => ℚ_[p]

omit [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic] in
theorem fixed_square (odd : 2 < p) (t : m ≡ 1 [MOD p]) : IsSquare (m:R) := by
  have a : PadicInt.toZMod (m:ℤ_[p]) = 1 := by
    rw [map_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr t,Nat.cast_one]
  rw [← PadicInt.coe_natCast,unit_square odd ((by rw [a];exact one_ne_zero) : PadicInt.toZMod (m:ℤ_[p]) ≠ 0),a]
  exact ⟨1,by simp⟩

omit [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic] in
theorem scale_given {x : R} (a : IsSquare (m:R)) (m0 : 0 < m) (c : ScalarH R) :
    givenValue ((m:R)*x) c ↔ givenValue x c := by
  obtain ⟨u,f⟩ := a
  have q : (m:R) ≠ 0 := by exact_mod_cast m0.ne'
  constructor
  · rintro ⟨v,t,rfl⟩
    exact value_factor (u := v) (k := u) (by rw [t,f,sq,mul_comm x])
  rintro ⟨v,t,rfl⟩
  let z := Units.mk0 (m:R) q * v
  have h : (z:R) = m*x := by simp [z,t]
  obtain ⟨w,g,i⟩ := value_factor (u := z) (k := u) (z := x) (by rw [h,f,sq,mul_comm x])
  exact ⟨z,h,(i.trans (congrArg value (Units.ext (g.trans t.symm)))).symm⟩

omit [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic] in
include e in
theorem scale_plane (a : IsSquare (m:R)) (m0 : 0 < m) (u : R) (x y : ScalarH R) :
    splitPlane B u x y ↔ splitPlane D u x y := by
  unfold splitPlane
  rw [e,Nat.cast_mul,show -((D:R)*m)*(10+2*u) = m*(-(D:R)*(10+2*u)) by ring,
    show (D:R)*m*(10+2*u) = m*((D:R)*(10+2*u)) by ring,
    show 4*u*((D:R)*m) = m*(4*u*D) by ring]
  simp only [scale_given a m0]

include e in
theorem mark_of_square {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) (sq : IsSquare (m:K)) :
    carry h k hg τ (mark r D K) = mark r B K :=
  (compare_mark h k hg τ e).mpr (by simpa using sq.map (algebraMap K (SplitField (τ g))))

theorem on_line {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (l : OnlyMark r D K) (u : OnlyMark r B K)
    (p : carry h k hg τ (mark r D K) = mark r B K) : Compatible h k hg τ := by
  intro x
  rw [u,l]
  change (_ = 0 ∨ _ = mark r B K) ↔ _
  rw [← p,(carry_bijective h k hg τ).injective.eq_iff,
    ← map_zero (carry h k hg τ),(carry_bijective h k hg τ).injective.eq_iff]

include e in
theorem at_two {d : ℕ} (c : Certified r d) (a : D ≡ 13 [MOD 40]) (b : B ≡ 13 [MOD 40])
    (sq : IsSquare (m:ℚ_[2])) (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[2]) :
    Compatible h k hg τ := by
  obtain ⟨y,P⟩ := has_twelve c a
  obtain ⟨z,Q⟩ := has_twelve c b
  have t := mark_of_square h k hg e τ sq
  unfold mark at t
  intro x
  have j := dyadic_image k c b Q (carry h k hg τ x)
  have l := dyadic_image h c a P x
  dsimp only at j l
  rw [j,l,← t,← carry_twelve h k hg τ c a b P Q,← map_add,← map_zero (carry h k hg τ)]
  simp only [(carry_bijective h k hg τ).injective.eq_iff]

end Twist
end
end CasselsRelations.Arith
