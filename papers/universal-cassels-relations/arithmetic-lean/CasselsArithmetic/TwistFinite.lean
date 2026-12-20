module

public import CasselsArithmetic.TwistUpdate
public import CasselsArithmetic.TwistRead
public import CasselsArithmetic.TwistRepair
public import CasselsArithmetic.TwistSum

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
def RepresentsInt (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic]
    (z : Plane.Coh (Xcurve r D) 2) (x : ℤ) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = x ∧ tests (markedTest r D) z = value u
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {S : Finset ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D) (b : Aligned o L f B)
    (t : Update D B S)
    {x y : ℤ} (ux : UnitsAt S x) (uy : UnitsAt S y)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "X" => Xcurve r D
local notation "Y" => Xcurve r B
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
local notation "T" => carry h k hg τ
local notation "P" => torsionWeilBrauerPairing (X⁄R) 2 (two_unit R)
local notation "Q" => torsionWeilBrauerPairing (Y⁄R) 2 (two_unit R)

include c v a b t ux uy in
set_option maxHeartbeats 1400000 in
theorem finite (z w : Plane.Coh X 2) (u : Plane.Coh (X⁄R) 2)
    (zx : RepresentsInt r D z x) (wy : RepresentsInt r D w y)
    (l : fstRead r D R u = 0) (j : (X).torsionRes τ 2 z - u ∈ (ordMap X R).range) :
    ∃ u' : Plane.Coh (Y⁄R) 2, fstRead r B R u' = 0 ∧
      T ((X).torsionRes τ 2 z) - u' ∈ (ordMap Y R).range ∧
      invMap R (Q u' (T ((X).torsionRes τ 2 w))) - invMap R (P u ((X).torsionRes τ 2 w)) =
        ZMod.toRatAddCircle 2 (term S x y ⟨p,Fact.out⟩) := by
  by_cases hp : p ∈ S
  · obtain ⟨_,odd,ns⟩ := t.fresh p hp
    have ns' : ¬IsSquare (5:R) := by
      simpa using (nonsquare_int (a := 5) odd (by simpa using ns)).2
    have d : p ∣ ∏ l ∈ S, l := Finset.dvd_prod_of_mem id hp
    simp only [term,ite_eq_left hp]
    exact repair h k hg τ odd ns' (moves h k hg τ t.mul odd ns d t.sf)
      (inert_image h c a v odd ns) _ _ u l j _ _
        (local_bit odd τ z (ux p hp) zx) (local_bit odd τ w (uy p hp) wy)
  have cmp : Compatible h k hg τ := by
    by_cases p2 : p = 2
    · subst p
      exact dyadic h k hg c a b t.mul t.forty τ
    exact away h k hg c v a b t.mul
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm p2))
      (t.away Fact.out hp) t.pos t.forty t.fixed τ
  refine ⟨T u,(carry_first h k hg τ u).trans l,?_,?_⟩
  · rw [← map_sub];exact (cmp _).mpr j
  rw [cup_carry,sub_self]
  simp [term,hp]

end Twist
end
end CasselsRelations.Arith
