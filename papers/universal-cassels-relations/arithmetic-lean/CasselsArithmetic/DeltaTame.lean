module

public import CasselsArithmetic.DeltaDefect
public import CasselsArithmetic.DeltaRational

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

variable [CharZero K] [X.IsElliptic] (s : AbsoluteGaloisGroup K)
    (neg : ∀ z : X.TorsionCoeff 4, s • z = -z)
    {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}

include neg in
omit [CharZero K] [X.IsElliptic] in
theorem same_tame (e : H1pi _ _ x = H1pi _ _ y) : x.val s = y.val s := by
  have h : H1pi _ _ (x-y) = 0 := sub_eq_zero.mpr e
  rw [QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff] at h
  obtain ⟨P,i⟩ := h
  have j : s • P = P := by
    apply inj X
    change s • up X P = _
    rw [neg,← map_neg]
    have t : P + P = 0 := by
      rw [← two_smul ℕ]
      exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
    rw [neg_eq_of_add_eq_zero_left t]
  have z := i s
  rw [j,sub_self] at z
  exact sub_eq_zero.mp z.symm

include neg in
omit [CharZero K] [X.IsElliptic] in
theorem tame_at {P : X.TorsionCoeff 8} {w : X.TorsionCoeff 2}
    (q : (4:ℕ) • P = inc X (up X w)) (e : Projects P x) :
    x.val s = w := by
  apply inj X
  rw [← e s,neg,show -half P - half P = -((2:ℕ) • half P) by rw [two_smul];abel]
  have t : (2:ℕ) • half P = up X w := by
    apply inc_inj X
    rw [map_nsmul,show inc X (half P) = (2:ℕ) • P from rfl,← mul_smul]
    exact q
  have k : w + w = 0 := by
    rw [← two_smul ℕ]
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp w.property)
  rw [t,← map_neg,neg_eq_of_add_eq_zero_left k]

theorem project_class (w : AddSubgroup.torsionBy X.toAffine.Point 2)
    {P : X.TorsionCoeff 8} (q : (4:ℕ) • P = inc X (up X (X.baseTorsionCoeff 2 w)))
    (e : Projects P x) :
    H1pi _ _ x = X.kummerMap 2 (two_unit K) w.val := by
  have h : (2:ℕ) • (half P).val = X.basePointCoeff w.val := by
    change (2:ℕ) • ((2:ℕ) • P.val) = _
    rw [← mul_smul,← AddSubgroup.coe_nsmul,show (2:ℕ)*2 = 4 by rfl,q]
    exact X.coe_baseTorsionCoeff w
  rw [kummerMap_eq_H1pi _ h]
  refine congrArg (H1pi _ _) (Subtype.ext (funext fun g => Subtype.ext ?_))
  exact (congrArg (fun z : X.TorsionCoeff 4 => z.val) (e g).symm).trans
    (coe_kummerCocycle h g).symm

end Delta
end
end CasselsRelations.Arith
