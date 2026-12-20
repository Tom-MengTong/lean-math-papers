module

public import CasselsArithmetic.SignedJump

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "X" => E r D
local notation "Y" => E r B
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
local notation "C" => carry h k hg τ
local notation "P" => torsionWeilBrauerPairing (X⁄R) 2 (two_unit R)
local notation "Q" => torsionWeilBrauerPairing (Y⁄R) 2 (two_unit R)

theorem cup_carry (z w : Plane.Coh (X⁄R) 2) : Q (C z) (C w) = P z w :=
  Plane.brauer _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective z w

set_option maxHeartbeats 1100000 in
/-- Repair one local error with the difference of the two marked lifts.
The correction is needed exactly for a nonsquare first reading. -/
theorem repair {I : Type} [Fintype I] {o : Old I} {n : ℕ} {L : Tail n I}
    {f : Site n I → ℕ} (c : Certified r o.d) (v : covered o r) (s : Aligned o L f D)
    {m : ℕ} (e : B = D*m) (odd : 2 < p) (np : ¬IsSquare (5:ZMod p))
    (d : p ∣ m) (sf : Squarefree m)
    (z w u : Plane.Coh (X⁄R) 2)
    (f : read r D R u = 0) (j : z-u ∈ (ordMap X R).range)
    (a b : F) (za : read r D R z = 0 ↔ a = 0) (wb : read r D R w = 0 ↔ b = 0) :
    ∃ u' : Plane.Coh (Y⁄R) 2, read r B R u' = 0 ∧
      C z - u' ∈ (ordMap Y R).range ∧
      invMap R (Q u' (C w)) - invMap R (P u w) = ZMod.toRatAddCircle 2 (a*b) := by
  have ns : ¬IsSquare (5:R) := by
    have a : ‖(5:R)‖ = 1 ∧ ¬IsSquare (5:R) := by
      simpa using nonsquare_int (a := 5) odd (by simpa using np)
    exact a.2
  have ne := moves h k hg τ e odd np d sf
  rcases (inert h c s v odd np _).mp j with q|q
  · have eq := sub_eq_zero.mp q
    have az := za.mp (by rw [eq,f])
    refine ⟨C u,(carry_first h k hg τ u).trans f,?_,?_⟩
    · rw [eq,sub_self];exact AddSubgroup.zero_mem _
    rw [cup_carry,sub_self,az,zero_mul,map_zero]
  change z-u = mark r D R at q
  have na : a ≠ 0 := by
    intro az
    apply mark_ne (r := r) (D := D) ns
    rw [← q,map_sub,za.mpr az,f,sub_self]
  let t := C (mark r D R) - mark r B R
  have zero : read r B R t = 0 := by
    rw [show t = C (mark r D R) - mark r B R from rfl,map_sub,
      carry_first,sub_eq_zero]
    exact mark_read.symm
  refine ⟨C u + t,?_,?_,?_⟩
  · rw [map_add,zero,add_zero];exact (carry_first h k hg τ u).trans f
  · rw [← sub_sub,← map_sub,q,show t = C (mark r D R) - mark r B R from rfl,sub_sub_cancel]
    exact ⟨_,rfl⟩
  rw [map_add,AddMonoidHom.add_apply,cup_carry,map_add,add_sub_cancel_left,
    (binary a).resolve_left na,one_mul]
  exact jump h k hg τ odd ns ne w b wb


end Signed
end
end CasselsRelations.Arith
