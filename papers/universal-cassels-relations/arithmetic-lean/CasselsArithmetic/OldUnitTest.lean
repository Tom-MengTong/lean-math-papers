module

public import CasselsArithmetic.OldUnitRoot

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]
variable {X : WeierstrassCurve ℚ_[p]}
open Mixed Delta

variable [X.IsElliptic] {T : X.TorsionCoeff 2} {s : AbsoluteGaloisGroup ℚ_[p]}

theorem binary_equal {x y : F} (h : x = 0 ↔ y = 0) : x = y := by
  by_cases e : x = 0
  · exact e.trans (h.mp e).symm
  exact ((binary x).resolve_left e).trans ((binary y).resolve_left (mt h.mpr e)).symm

theorem read_eq {z : C} {d : K} (o : 2 < p) (k : ResiduePair.Tame (p := p) s)
    (n : d ≠ 0) (b : V (z^2) = V (ι d)) {q : Prop} [Decidable q]
    (a : s z = (if q then 1 else -1)*z) :
    (if q then (0:F) else 1) = (d.valuation : F) := by
  have u : z ≠ 0 := by
    intro i
    rw [i,zero_pow (by decide),map_zero] at b
    exact (map_ne_zero V |>.mpr ((map_ne_zero ι).mpr n)) b.symm
  have c : s (z^2) = z^2 := by
    rw [map_pow,a,mul_pow]
    split <;> simp
  apply binary_equal
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat,← read o k n c b,a]
  split
  · simp
  · simp [neg_eq_self,u]

set_option maxHeartbeats 800000 in
theorem Root.inertia (u : Root T) (o : 2 < p) (k : ResiduePair.Tame (p := p) s)
    (P : (X⁄C).toAffine.Point) (n : P+P ≠ 0) (R : X.TorsionCoeff 2)
    (c : s • X.pointCoeffEquiv P = X.pointCoeffEquiv P + R.val)
    {d : K} (m : d ≠ 0) (v : V ((P+P).xCoord-u.e) = V (ι d)) :
    ResiduePair.bit X T R = (d.valuation : F) := by
  let f := X.pointCoeffEquiv
  obtain ⟨r,l⟩ := f.surjective R.val
  have a : Point.map s.toAlgHom P = P+r := by
    rw [smul_pointCoeffEquiv] at c
    apply f.injective
    rw [map_add,l]
    exact c
  have t : r+r = 0 := f.injective (by rw [map_zero,map_add,l,← AddSubgroup.coe_add,two_zero];rfl)
  rw [ResiduePair.bit_test u.nz,test_eval,← sub_chip,← l,u.coord]
  change lineChip (f (.some _ _ u.ns)) (f r) = _
  rw [raw_chip f]
  have i := read_eq o k m (by rw [radical_eq u.ns u.dy n];exact v)
    (radical_move u.ns u.dy n t s (u.fixed s) a)
  by_cases j : r = 0 ∨ r = Point.some u.e 0 u.ns
  · rw [lineChip,ite_eq_left j];rwa [ite_eq_left j] at i
  rw [lineChip,ite_eq_right j];rwa [ite_eq_right j] at i

end OldUnit
end
end CasselsRelations.Arith
