module

public import CasselsArithmetic.TwistFixed
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
theorem plane_card (W : WeierstrassCurve R) [W.IsElliptic] (odd : 2 < p)
    (e : Nat.card (H0 (AbsoluteGaloisGroup R) (W.TorsionCoeff 2)) = 2) :
    Nat.card (Plane.Coh W 2) = 4 := by
  have hu := two_unit R
  have c : Nat.card (W.TorsionCoeff 2) = 4 := W.natCard_torsionCoeff hu
  let _ : Finite (W.TorsionCoeff 2) := Nat.finite_of_card_ne_zero (by rw [c];decide)
  have q : padicValNat p 4 = 0 := by
    rw [Nat.padicValNat_def]
    apply multiplicity_eq_zero_of_not_dvd
    intro dv
    have pr := (Fact.out : p.Prime)
    have d := pr.dvd_of_dvd_pow (show p ∣ 2^2 from dv)
    exact odd.not_ge (Nat.le_of_dvd (by decide) d)
  have b := Nat.card_congr (Equiv.ofBijective _
    (explicitCoeff0_bijective _ _ (W.torsionCoeffWeilDual_bijective 2 hu)))
  unfold Plane.Coh
  rw [natCard_H1_eq_mul p R (W.TorsionCoeff 2),natCard_H2_eq_natCard_H0_internalHom hu
    (W.TorsionCoeff 2) (fun x => AddSubgroup.torsionBy.nsmul x),← b,e,c,q,mul_zero,pow_zero]
  decide

theorem coh_double {K : Type} [Field K] {W : WeierstrassCurve K} (x : Plane.Coh W 2) :
    x+x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    have e : z+z = 0 := by
      apply Subtype.ext
      funext σ
      change z.val σ + z.val σ = 0
      rw [← two_smul ℕ]
      exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (z.val σ).property)
    rw [← QuotientAddGroup.mk_add,e,QuotientAddGroup.mk_zero]

end Twist
end
end CasselsRelations.Arith
