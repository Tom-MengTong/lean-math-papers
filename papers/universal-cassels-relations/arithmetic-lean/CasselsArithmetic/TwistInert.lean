module

public import CasselsArithmetic.TwistCross
public import CasselsArithmetic.TwistMark

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "X" => Xcurve r D
local notation "Y" => Xcurve r B

theorem mark_read : fstRead r B R (mark r B R) = fstRead r D R (mark r D R) := by
  obtain ⟨v,t,j⟩ := first_mark (r := r) (D := D) (K := R)
  obtain ⟨u,f,i⟩ := first_mark (r := r) (D := B) (K := R)
  rw [fstRead,fstRead,j,i,show u = v from Units.ext (f.trans t.symm)]

omit [(Xcurve r B).IsElliptic] in
theorem mark_ne (ns : ¬IsSquare (5:R)) : fstRead r D R (mark r D R) ≠ 0 := by
  obtain ⟨v,t,j⟩ := first_mark (r := r) (D := D) (K := R)
  rw [fstRead,j,ne_eq,value_zero_iff,t]
  exact ns

variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
local notation "U" => carry h k hg τ (mark r D R)
local notation "V" => mark r B R

theorem moves {m : ℕ} (e : B = D*m) (odd : 2 < p) (ns : ¬IsSquare (5:ZMod p))
    (d : p ∣ m) (s : Squarefree m) : U ≠ V := by
  have a : ‖(5:R)‖ = 1 ∧ ¬IsSquare (5:R) := by
    simpa using nonsquare_int (a := 5) odd (by simpa using ns)
  rw [ne_eq,compare_mark h k hg τ e,upstairs (by rw [← map_pow,hg,map_ofNat]) a.2]
  exact not_or.mpr ⟨no_square_norm (norm_twist s d),
    no_square_norm (by rw [norm_mul,a.1,mul_one,norm_twist s d])⟩

set_option maxHeartbeats 900000 in
theorem jump (odd : 2 < p) (ns : ¬IsSquare (5:R)) (ne : U ≠ V)
    (w : Plane.Coh (X⁄R) 2) (b : F) (hw : fstRead r D R w = 0 ↔ b = 0) :
    invMap R ((Y⁄R).torsionWeilBrauerPairing 2 (two_unit R) (U-V) (carry h k hg τ w)) =
      ZMod.toRatAddCircle 2 b := by
  apply local_cross (fstRead r B R) (plane_card _ odd (fixed_card k hg τ ns))
    ne (mark_ne ns) _ _ _ _ _ (by rw [fstRead,carry_first]; exact hw)
  · rw [fstRead,carry_first]
    exact mark_read.symm
  · unfold carry
    rw [Plane.brauer _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective]
    exact weil_kummer_zero _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
  · exact weil_kummer_zero _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩

end Twist
end
end CasselsRelations.Arith
