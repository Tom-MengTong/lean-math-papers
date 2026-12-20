module

public import CasselsArithmetic.XWeil
public import CasselsArithmetic.WeilSelf

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace XWeight
variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} [W.IsElliptic]
  (a : W.a₁ = 0) (b : W.a₃ = 0)
local notation "G" => AbsoluteGaloisGroup K
local notation "C" => SeparableClosure K
local notation "E" => (W⁄(SeparableClosure K))
local notation "M" => W.TorsionCoeff 2

def indexed (a : W.a₁ = 0) (b : W.a₃ = 0) {m : ℕ} (d : m = 2) : ThetaWeight W m :=
  d.symm ▸ build a b

theorem indexed_weil (a : W.a₁ = 0) (b : W.a₃ = 0) {m : ℕ} (d : m = 2)
    (u : IsUnit (m : K)) : (indexed a b d).Weil u := by
  subst m;exact weil a b u

theorem indexed_val (a : W.a₁ = 0) (b : W.a₃ = 0) {m : ℕ} (d : m = 2)
    (x y : W.TorsionCoeff m) :
    (((indexed a b d).c x y).toMul : C) = liftVal x.val y.val := by
  subst m;rfl

theorem q_two (a : W.a₁ = 0) (b : W.a₃ = 0) {m : ℕ} (d : m = 2)
    (z : H1 G (W.TorsionCoeff m)) : (2:ℕ) • (indexed a b d).q z = 0 := by
  subst m
  let A := indexed a b (rfl : 2 = 2)
  have e := indexed_weil a b rfl (two_unit K)
  have p := A.q_add e z z
  have t : z+z = 0 := by
    induction z using QuotientAddGroup.induction_on with
    | _ f =>
      change H1pi G M (f+f) = 0
      have h : f+f = 0 := by
        apply Subtype.ext
        funext g
        apply Subtype.ext
        exact (two_nsmul _).symm.trans (AddSubgroup.torsionBy.nsmul_iff.mp (f.val g).property)
      rw [h,map_zero]
  rw [t,weil_self_zero,add_zero,A.q_kummer e _ (zero_mem _)] at p
  rw [two_nsmul]
  exact p.symm

variable {L : Type} [Field L] [Algebra K L] [CharZero L]
    (ι : SeparableClosure K →ₐ[K] SeparableClosure L)

omit [W.IsElliptic] in
theorem lift_change (T P : W.PointCoeff) :
    ι (liftVal T P) = liftVal (W.pointCoeffBaseChange ι T) (W.pointCoeffBaseChange ι P) := by
  obtain ⟨S,rfl⟩ := W.pointCoeffEquiv.surjective T
  obtain ⟨Q,rfl⟩ := W.pointCoeffEquiv.surjective P
  rcases S with _ | ⟨u,y,h⟩ <;> rcases Q with _ | ⟨x,z,p⟩ <;>
    simp only [← Point.zero_def,map_zero,pointCoeffBaseChange_pointCoeffEquiv_some,
      liftVal,AddEquiv.symm_apply_apply,weight]
  · exact map_one ι
  · exact map_one ι
  · exact map_one ι
  unfold den
  by_cases e : x = u
  · rw [ite_eq_left e, ite_eq_left (congrArg ι e)]
    change ι (3*u^2+2*algebraMap K C W.a₂*u+algebraMap K C W.a₄) =
      3*ι u^2+2*algebraMap L (SeparableClosure L) (algebraMap K L W.a₂)*ι u+
        algebraMap L (SeparableClosure L) (algebraMap K L W.a₄)
    simp [map_ofNat,← IsScalarTower.algebraMap_apply]
  · rw [ite_eq_right e,ite_eq_right (show ι x ≠ ι u from fun h => e (ι.injective h)),map_sub]
end XWeight

end
end CasselsRelations.Arith
