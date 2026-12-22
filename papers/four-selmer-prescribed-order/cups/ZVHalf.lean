import ZUPlane
import CasselsArithmetic.FourLiftPoint

/-! Local four-lifts made from actual points. Both target coordinates
are read off the same lift. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith
open Classical
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {A : CharBit K}
    {T U : X.TorsionCoeff 2} {i : SeparableClosure K}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
local notation "V" => X.TorsionCoeff 2

def FromPoint {x : Z1 G V} (f : Lift x) : Prop := f.onCurve (FourLift.identity X)

theorem Reads.delta {f z : Lift x} {n : U ≠ 0} {v w : L}
    (a : Reads f A n v) (b : Reads z A n w) (g : G) (k : A.bit g = 0) :
    Sees (K:=K) g (v*w) (test n ((diff f z).val g)) := by
  obtain ⟨r,j,u⟩ := a g k
  obtain ⟨s,t,y⟩ := b g k
  have e : (diff f z).val g = r+s := by
    apply inj X
    rw [diff_eq,map_add,j,t,add_comm,sub_eq_add_neg]
    have h : -r = r := neg_eq_of_add_eq_zero_left (two_zero r)
    rw [←j,←map_neg,h]
  rw [e,map_add]
  exact u.mul y

set_option maxHeartbeats 900000
theorem lift_point (p : ∀ g : G, x.val g = select T (A.bit g))
    {a b : L} (q : (X⁄(SeparableClosure K)).toAffine.Nonsingular a b)
    (v : ∀ g : G, g • (X.pointCoeffEquiv (.some _ _ q)) - X.pointCoeffEquiv (.some _ _ q) =
      (x.val g).val) :
    ∃ f : Lift x, FromPoint f ∧ ∀ {U : V} {i : L} (u : Face U i), Reads f A u.nz (a-i) := by
  obtain ⟨P,z⟩ := (X.kummerShortExact 2 (two_unit K)).proj_surjective
    (X.pointCoeffEquiv (.some _ _ q))
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at z
  have t (g : G) : (2:ℕ) • (g • P - P) = (x.val g).val := by
    rw [smul_sub,smul_comm (2:ℕ),z,v]
  obtain ⟨f,w⟩ := lift_at (FourLift.identity X) (x:=x) P t
  refine ⟨f,⟨P,w⟩,?_⟩
  intro U i u g hg
  have k : (2:ℕ) • f.a.val g = 0 := by
    rw [f.twice,p,hg,select,ite_eq_left rfl,map_zero]
  let r := cut (f.a.val g) k
  refine ⟨r,rfl,read_half u.nz u.ns u.dy u.coord g (u.fixed g) P q ?_ r ?_⟩
  · rw [←two_smul ℕ,z]
  have hr : r.val = g • P - P := w g
  rw [hr,add_sub_cancel]

theorem split_lift (p : ∀ g : G, x.val g = select T (A.bit g))
    (l : ∀ g, A.bit g = 0) :
    ∃ f : Lift x, FromPoint f ∧ ∀ {U : V} (n : U ≠ 0), Reads f A n 1 := by
  let f : Lift x := ⟨0,fun g => by
    change (2:ℕ) • (0:X.TorsionCoeff 4) = _
    rw [smul_zero,p,l,select,ite_eq_left rfl,map_zero]⟩
  refine ⟨f,⟨0,fun g => ?_⟩,?_⟩
  · rw [smul_zero,sub_zero];rfl
  intro U n g _
  exact ⟨0,map_zero _,1,one_pow _,by rw [map_zero,eps_zero,one_mul,map_one]⟩

#print axioms lift_point
#print axioms split_lift
end FourSelmer.Bridge
