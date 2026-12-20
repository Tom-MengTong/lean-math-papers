module

public import CasselsArithmetic.OldUnitTest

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
open ResiduePair
variable [X.IsElliptic] {T : X.TorsionCoeff 2} {s t : AbsoluteGaloisGroup ℚ_[p]} {d : ℚ_[p]}
local notation "M" => X.TorsionCoeff 2

/-- One separated root and the valuation of the tangent factor at either
of the two roots that have the same reduction. -/
structure Collision (T : M) (d : K) where
  smooth : Root T
  nonzero : d ≠ 0
  pos : V (ι d) < 1
  near : ∀ w, ResiduePair.bit X T w = 1 → ∃ u : Root w,
    V (u.e - smooth.e) = 1 ∧ V u.slope = V (ι d)^2

set_option maxHeartbeats 800000 in
theorem Collision.nodal (b : Collision T d) (o : 2 < p) (k : Tame (p := p) s)
    (Q : X.PointCoeff) (R w : M)
    (h : s • Q = Q+R.val) (j : t • (Q+Q) = (Q+Q) + w.val)
    (f : ResiduePair.bit X T w = 1) (y : M) :
    ResiduePair.bit X R y = (d.valuation : F) * ResiduePair.bit X T y := by
  obtain ⟨u,e,l⟩ := b.near w f
  obtain ⟨P,rfl⟩ := X.pointCoeffEquiv.surjective Q
  rw [← map_add,smul_pointCoeffEquiv,u.coord,← map_add] at j
  obtain ⟨n,z⟩ := u.translate t (P+P) (X.pointCoeffEquiv.injective j)
  have a : V ((P+P).xCoord-u.e) = V (ι d) :=
    norm_product t (by rw [z]; exact l)
  have m : V ((P+P).xCoord-b.smooth.e) = V (ι 1) := by
    rw [map_one,map_one,← sub_add_sub_cancel (P+P).xCoord u.e b.smooth.e,
      Valuation.map_add_eq_of_lt_right _ (by rw [a,e];exact b.pos),e]
  have g := b.smooth.inertia o k P n R h one_ne_zero m
  have v := u.inertia o k P n R h b.nonzero a
  rw [Padic.valuation_one,Int.cast_zero,bit_test b.smooth.nz,test_ker] at g
  rw [← v]
  rcases g with rfl|rfl
  · simp
  rw [ResiduePair.symmetric w R,f,one_mul]


def Witness (T : M) (s t : G) : Prop :=
  ∃ (P : X.PointCoeff) (R w : M), s • P = P + R.val ∧
    t • (P+P) = (P+P) + w.val ∧ ResiduePair.bit X T w = 1

theorem Collision.full (b : Collision T d) (o : 2 < p) (k : Tame (p := p) s)
    (u : Witness T s t) (Q : X.PointCoeff) (R w : M)
    (h : s • Q = Q+R.val) (j : t • (Q+Q) = (Q+Q) + w.val)
    (y : M) :
    ResiduePair.bit X R y = (d.valuation : F) * ResiduePair.bit X T w * ResiduePair.bit X T y := by
  rcases binary (ResiduePair.bit X T w) with f|f
  · obtain ⟨P,S,v,l,m,i⟩ := u
    have a := b.nodal o k (P+Q) (S+R) (v+w)
      (by rw [smul_add,l,h,AddSubgroup.coe_add];abel)
      (t := t)
      (by rw [add_add_add_comm P Q P Q,smul_add,m,j,AddSubgroup.coe_add];abel)
      (by rw [map_add,i,f,add_zero]) y
    rw [map_add,AddMonoidHom.add_apply,b.nodal o k P S v l m i y] at a
    rw [f,mul_zero,zero_mul]
    exact add_left_cancel (a.trans (add_zero _).symm)
  rw [f,mul_one]
  exact b.nodal o k Q R w h j f y


end OldUnit
end
end CasselsRelations.Arith
