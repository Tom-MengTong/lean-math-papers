module

public import CasselsArithmetic.TwoTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] {W : WeierstrassCurve K} [W.IsElliptic]

def reindex {n : ℕ} (d : n = 2)
    (χ : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2) :
    W.TorsionCoeff n →+[AbsoluteGaloisGroup K] KummerCoeff K 2 := by subst n;exact χ

omit [CharZero K] [DecidableEq K] [W.IsElliptic] in
theorem reindex_eq {n : ℕ} (d : n = 2)
    (χ : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2)
    (x : W.TorsionCoeff n) : ∃ y, x.val = y.val ∧ reindex (W := W) d χ x = χ y := by
  subst n
  exact ⟨x,rfl,rfl⟩

theorem reindex_eval {n : ℕ} (d : n = 2) (m : IsUnit (n:K))
    (χ : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2) (P : W.toAffine.Point) :
    tests (W := W) χ (W.kummerMap 2 (two_unit K) P) =
    explicitCoeff1 _ _ (reindex (W := W) d χ) continuous_of_discreteTopology (W.kummerMap n m P) := by
  subst n;rfl

variable {V : WeierstrassCurve K} [V.IsElliptic] {x y u v : K}
    (p : W.toAffine.Nonsingular x y)
    (q : W.toAffine.Nonsingular u v) (b : W.toAffine.polynomialY.evalEval u v = 0)

/-- On the kernel of the marked projection the second character
reads exactly the source scalar of the complementary isogeny. -/
theorem second_lift (n : x ≠ u) (ψ : Isogeny W.toAffine V.toAffine)
    (d : ψ.degree = 2) (kill : (ofIsogeny ψ).pointMap (.some x y p) = 0)
    (η : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2)
    (i : Function.Bijective η) (Q : V.toAffine.Point) :
    tests (W.twoTorsionCharacter q b (two_unit K))
      (W.kummerMap 2 (two_unit K) ((ofIsogeny ψ.dual).pointMap Q)) =
      explicitCoeff1 _ _ η continuous_of_discreteTopology (ψ.kummerMap Q) := by
  have m : IsUnit (ψ.degree:K) := by rw [d];exact two_unit K
  let χ := reindex (W := W) d (W.twoTorsionCharacter q b (two_unit K))
  have j : χ.comp ψ.kerCoeffToTorsionCoeff = η := by
    ext1 t
    apply two_ext (natCard_kummerCoeff (two_unit K))
    change χ (ψ.kerCoeffToTorsionCoeff t) = 0 ↔ _
    rw [← map_zero η,i.injective.eq_iff,map_zero]
    constructor
    · intro z
      obtain ⟨a,ha,ca⟩ := reindex_eq (W := W) d (W.twoTorsionCharacter q b (two_unit K))
        (ψ.kerCoeffToTorsionCoeff t)
      change χ _ = _ at ca
      rw [ca,twoTorsionCharacter_eq_zero_iff,← ha,ψ.coe_kerCoeffToTorsionCoeff] at z
      rcases z with h|h
      · exact Subtype.ext h
      have y' := (geometric_kernel p ψ d kill (ψ.kerCoeffToTorsionCoeff t)).mp (by
        apply Subtype.ext
        rw [Isogeny.coe_torsionCoeffToDualKerCoeff,ψ.coe_kerCoeffToTorsionCoeff]
        exact t.property)
      rw [ψ.coe_kerCoeffToTorsionCoeff] at y'
      rcases y' with l|l
      · exact Subtype.ext l
      have t' := W.basePointCoeff_injective (l.symm.trans h)
      rw [Point.some.injEq] at t'
      exact (n t'.1).elim
    · rintro rfl;rw [map_zero,map_zero]
  rw [reindex_eval (W := W) d m,← ψ.explicitCoeff1_kerCoeffToTorsionCoeff_kummerMap,
    ← AddMonoidHom.comp_apply,← explicitCoeff1_comp]
  exact congrArg (fun f : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2 =>
    explicitCoeff1 _ _ f continuous_of_discreteTopology (ψ.kummerMap Q)) j
end
end CasselsRelations.Arith
