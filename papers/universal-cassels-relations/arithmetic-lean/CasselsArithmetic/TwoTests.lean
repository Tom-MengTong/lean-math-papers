module

public import CasselsArithmetic.LocalFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] {W : WeierstrassCurve K} [W.IsElliptic]

abbrev tests (f : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2) :=
  explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2) f continuous_of_discreteTopology

/- A coboundary with values in μ₂ is the zero cocycle. -/
omit [DecidableEq K] [W.IsElliptic] in
theorem test_zero (f : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2)
    (z : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2))
    (e : tests (W := W) f z = 0) (σ : AbsoluteGaloisGroup K) :
    f (z.val σ) = 0 := by
  rw [tests,explicitCoeff1_mk,H1pi_eq_zero_iff] at e
  obtain ⟨m,hm⟩ := mem_B1_iff.mp e
  have j : σ • m = m := two_ext (natCard_kummerCoeff (two_unit K)) (by simp)
  have t := hm σ
  rw [j,sub_self] at t
  exact (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ σ).symm.trans t.symm

variable {x y u v : K}
    (p : W.toAffine.Nonsingular x y) (e : W.toAffine.polynomialY.evalEval x y = 0)
    (q : W.toAffine.Nonsingular u v) (d : W.toAffine.polynomialY.evalEval u v = 0)

theorem separate_tests (n : x ≠ u) (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2))
    (l : tests (W.twoTorsionCharacter p e (two_unit K)) a =
         tests (W.twoTorsionCharacter p e (two_unit K)) b)
    (r : tests (W.twoTorsionCharacter q d (two_unit K)) a =
         tests (W.twoTorsionCharacter q d (two_unit K)) b) : a = b := by
  rw [← sub_eq_zero,← map_sub] at l r
  rw [← sub_eq_zero]
  generalize a-b = c at *
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    have h : z = 0 := by
      apply Subtype.ext
      funext σ
      apply Subtype.ext
      have h₁ := (W.twoTorsionCharacter_eq_zero_iff p e (two_unit K)).mp
        (test_zero (W := W) _ z l σ)
      have h₂ := (W.twoTorsionCharacter_eq_zero_iff q d (two_unit K)).mp
        (test_zero (W := W) _ z r σ)
      rcases h₁ with h|h
      · exact h
      rcases h₂ with k|k
      · exact k
      have neq := W.basePointCoeff_injective (h.symm.trans k)
      rw [Point.some.injEq] at neq
      exact (n neq.1).elim
    rw [h,QuotientAddGroup.mk_zero]
end
end CasselsRelations.Arith
