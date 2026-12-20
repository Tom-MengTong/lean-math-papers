module

public import CasselsArithmetic.TwistInert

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
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
local notation "T" => carry h k hg τ
local notation "P" => torsionWeilBrauerPairing (X⁄R) 2 (two_unit R)
local notation "Q" => torsionWeilBrauerPairing (Y⁄R) 2 (two_unit R)

theorem cup_carry (z w : Plane.Coh (X⁄R) 2) : Q (T z) (T w) = P z w :=
  Plane.brauer _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective z w

set_option maxHeartbeats 1100000 in
/-- Repair one local error with the difference of the two marked lifts.
The correction is needed exactly for a nonsquare first reading. -/
theorem repair (odd : 2 < p) (ns : ¬IsSquare (5:R))
    (ne : T (mark r D R) ≠ mark r B R) (l : OnlyMark r D R)
    (z w u : Plane.Coh (X⁄R) 2)
    (f : fstRead r D R u = 0) (j : z-u ∈ (ordMap X R).range)
    (a b : F) (za : fstRead r D R z = 0 ↔ a = 0) (wb : fstRead r D R w = 0 ↔ b = 0) :
    ∃ u' : Plane.Coh (Y⁄R) 2, fstRead r B R u' = 0 ∧
      T z - u' ∈ (ordMap Y R).range ∧
      invMap R (Q u' (T w)) - invMap R (P u w) = ZMod.toRatAddCircle 2 (a*b) := by
  rcases (l _).mp j with q|q
  · have eq := sub_eq_zero.mp q
    have az := za.mp (by rw [eq,f])
    refine ⟨T u,(carry_first h k hg τ u).trans f,?_,?_⟩
    · rw [eq,sub_self];exact AddSubgroup.zero_mem _
    rw [cup_carry,sub_self,az,zero_mul,map_zero]
  change z-u = mark r D R at q
  have na : a ≠ 0 := by
    intro az
    apply mark_ne (r := r) (D := D) ns
    rw [← q,map_sub,za.mpr az,f,sub_self]
  let t := T (mark r D R) - mark r B R
  have zero : fstRead r B R t = 0 := by
    rw [show t = T (mark r D R) - mark r B R from rfl,map_sub,
      fstRead,carry_first,sub_eq_zero]
    exact mark_read.symm
  refine ⟨T u + t,?_,?_,?_⟩
  · rw [map_add,zero,add_zero];exact (carry_first h k hg τ u).trans f
  · rw [← sub_sub,← map_sub,q,show t = T (mark r D R) - mark r B R from rfl,sub_sub_cancel]
    exact ⟨_,rfl⟩
  rw [map_add,AddMonoidHom.add_apply,cup_carry,map_add,add_sub_cancel_left,
    (binary a).resolve_left na,one_mul]
  exact jump h k hg τ odd ns ne w b wb

end Twist
end
end CasselsRelations.Arith
