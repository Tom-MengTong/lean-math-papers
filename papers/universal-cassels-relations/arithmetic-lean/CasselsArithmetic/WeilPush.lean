module

public import CasselsArithmetic.XTheta

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace MS
variable {K : Type} [Field K] [CharZero K] {W V : WeierstrassCurve K}
  [W.IsElliptic] [V.IsElliptic] (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2)
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => Isogeny.Hom.KerCoeff (ofIsogeny ψ)
local notation "R" => Isogeny.Hom.KerCoeff (ofIsogeny ψ.dual)
local notation "π₁" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ.dual)
local notation "π₂" => Isogeny.Hom.pointCoeffMap (ofIsogeny ψ)

/-- Evaluate the ordinary Weil pairing on points, supplying torsion proofs separately. -/
def e₂ (P Q : V.PointCoeff) (a : (2:ℕ) • P = 0) (b : (2:ℕ) • Q = 0) : UnitsCoeff K :=
  kummerCoeffInclHom K 2 (V.torsionCoeffWeilPairing 2 (two_unit K)
    ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr a⟩ ⟨Q,AddSubgroup.torsionBy.nsmul_iff.mpr b⟩)

include d

omit [CharZero K] in
theorem right_two (Q : R) : (2:ℕ) • Q.val = 0 := by
  rw [← d,← ψ.degree_dual]
  rw [← ψ.dual.coe_kerCoeffToTorsionCoeff Q]
  exact AddSubgroup.torsionBy.nsmul_iff.mp (ψ.dual.kerCoeffToTorsionCoeff Q).property

omit [CharZero K] in
theorem comp (P : V.PointCoeff) : π₂ (π₁ P) = (2:ℕ) • P := by
  have e := ψ.dual.pointCoeffMap_dual_pointCoeffMap P
  rw [Isogeny.dual_dual,Isogeny.degree_dual,d] at e
  exact e

theorem nonzero_pair (u : IsUnit (ψ.degree : K)) (A : L) (Q : R) (a : A ≠ 0) (b : Q ≠ 0) :
    ψ.kerCoeffWeilPairing u A Q ≠ 0 := by
  intro e
  apply b
  apply ψ.kerCoeffWeilPairing_nondegenerate_right u
  intro P
  by_cases p : P = 0
  · rw [p,map_zero,AddMonoidHom.zero_apply]
  rw [two_ext (ψ.natCard_kerCoeff_eq_degree.trans d) (iff_of_false p a),e]

omit d in
theorem neg_unit {m : ℕ} (h : m = 2) (x : KummerCoeff K m) (a : x ≠ 0) :
    kummerCoeffInclHom K m x = kummerCoeffInclHom K 2 mu2NegOne := by
  subst m
  let _ := (two_unit K).invertible
  exact congrArg _ (two_ext (natCard_kummerCoeff (two_unit K)) (iff_of_false a mu2NegOne_ne_zero))

/-- Pointwise compatibility in the first argument, also valid for noncocycles. -/
theorem push (u : IsUnit (ψ.degree : K)) (P : V.PointCoeff) (A : L) (Q : R)
    (h : π₁ P = A.val) (p : (2:ℕ) • P = 0) :
    e₂ P Q.val p (right_two ψ d Q) =
      kummerCoeffInclHom K ψ.degree (ψ.kerCoeffWeilPairing u A Q) := by
  let x : V.TorsionCoeff 2 := ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr p⟩
  let y : V.TorsionCoeff 2 := ⟨Q.val,AddSubgroup.torsionBy.nsmul_iff.mpr (right_two ψ d Q)⟩
  change kummerCoeffInclHom K 2 (V.torsionCoeffWeilPairing 2 _ x y) = _
  by_cases b : Q = 0
  · have k : y = 0 := by subst Q; rfl
    rw [k,b,map_zero,map_zero,map_zero,map_zero]
  have q : y ≠ 0 := fun e => b (Subtype.ext (show Q.val = 0 from congrArg Subtype.val e))
  by_cases a : A = 0
  · have h₀ : π₁ P = 0 := h.trans (congrArg Subtype.val a)
    have j : x = 0 ∨ x = y := by
      by_cases n : P = 0
      · exact .inl (Subtype.ext n)
      have k : (⟨P,h₀⟩ : R) ≠ 0 := fun e => n (congrArg Subtype.val e)
      have v := two_ext (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
        (iff_of_false k b)
      exact .inr (Subtype.ext (show P = Q.val from congrArg Subtype.val v))
    rw [a,map_zero,AddMonoidHom.zero_apply]
    rcases j with j|j
    · rw [j,map_zero,AddMonoidHom.zero_apply,map_zero,map_zero]
    rw [j,torsionCoeffWeilPairing_self,map_zero,map_zero]
  have m : π₁ P ≠ 0 := fun z => a (Subtype.ext (h.symm.trans z))
  have nx : x ≠ 0 := fun eq => m (by rw [show P = 0 from congrArg Subtype.val eq,map_zero])
  have ne : x ≠ y := fun eq => m (by rw [show P = Q.val from congrArg Subtype.val eq];exact Q.property)
  rw [torsionCoeffWeilPairing_two_eq_mu2NegOne _ nx q ne,neg_unit d _ (nonzero_pair ψ d u A Q a b)]

end MS

end
end CasselsRelations.Arith
