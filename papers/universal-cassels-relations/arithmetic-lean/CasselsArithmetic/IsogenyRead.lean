module

public import CasselsArithmetic.TwoCoefficients
public import CasselsArithmetic.PureSelmer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
variable {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
variable {x y : K}
    (t : W.toAffine.Nonsingular x y) (ty : W.toAffine.polynomialY.evalEval x y = 0)

/-- A character into the square roots of unity with this kernel reads
the descent unit. This auxiliary statement allows the domain to have
index φ.degree instead of a literal 2. -/
theorem read_kernel {n : ℕ} (d : n = 2) (hn : IsUnit (n : K))
    (χ : W.TorsionCoeff n →+[AbsoluteGaloisGroup K] KummerCoeff K 2)
    (test : ∀ S, χ S = 0 ↔ (S : W.PointCoeff) = 0 ∨
       (S : W.PointCoeff) = W.basePointCoeff (.some x y t)) (P : W.toAffine.Point) :
    explicitCoeff1 _ _ χ continuous_of_discreteTopology (W.kummerMap n hn P) =
    value (W.twoDescentUnit t ty P) := by
  subst n
  have eq : χ = W.twoTorsionCharacter t ty (two_unit K) := by
    ext1 S
    exact two_ext (natCard_kummerCoeff (two_unit K)) ((test S).trans
      (W.twoTorsionCharacter_eq_zero_iff t ty (two_unit K)).symm)
  rw [eq]
  exact explicitCoeff1_twoTorsionCharacter_kummerMap _ _ _ _

variable (φ : Isogeny W.toAffine V.toAffine) (d : φ.degree = 2)
    (kill : (ofIsogeny φ).pointMap (.some x y t) = 0)

include d kill in
theorem geometric_kernel (S : W.TorsionCoeff φ.degree) :
    φ.torsionCoeffToDualKerCoeff S = 0 ↔ (S : W.PointCoeff) = 0 ∨
      (S : W.PointCoeff) = W.basePointCoeff (.some x y t) := by
  have m : W.basePointCoeff (.some x y t) ∈ (ofIsogeny φ).pointCoeffMap.ker := by
    change (ofIsogeny φ).pointCoeffMap (W.basePointCoeff (.some x y t)) = 0
    rw [Isogeny.Hom.pointCoeffMap_basePointCoeff,
      kill,map_zero]
  let z : (ofIsogeny φ).KerCoeff := ⟨_,m⟩
  have nz : z ≠ 0 := fun h => Point.some_ne_zero t (W.basePointCoeff_injective
    ((show W.basePointCoeff _ = 0 from congrArg Subtype.val h).trans (map_zero _).symm))
  rw [← Subtype.val_inj,Isogeny.coe_torsionCoeffToDualKerCoeff,ZeroMemClass.coe_zero]
  constructor
  · intro e
    let a : (ofIsogeny φ).KerCoeff := ⟨S.val,e⟩
    by_cases h : a = 0
    · exact Or.inl (congrArg Subtype.val h)
    exact Or.inr (congrArg Subtype.val (((Nat.card_eq_two_iff' (0:(ofIsogeny φ).KerCoeff)).mp
      (φ.natCard_kerCoeff_eq_degree.trans d)).unique h nz))
  · rintro (e|e)
    · rw [e,map_zero]
    · rw [e,Isogeny.Hom.pointCoeffMap_basePointCoeff,kill,map_zero]

include d kill in
theorem isogeny_read :
    ∃ η : (ofIsogeny φ.dual).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2,
      Function.Bijective η ∧ ∀ P : W.toAffine.Point,
      explicitCoeff1 _ _ η continuous_of_discreteTopology (φ.dual.kummerMap P) =
        value (W.twoDescentUnit t ty P) := by
  obtain ⟨η,bij⟩ := identify_two (G := AbsoluteGaloisGroup K)
    (φ.dual.natCard_kerCoeff_eq_degree.trans (φ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit K))
  refine ⟨η,bij,fun P => ?_⟩
  have hn : IsUnit (φ.degree:K) := by rw [d];exact two_unit K
  rw [← φ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap hn P,
    ← AddMonoidHom.comp_apply,← explicitCoeff1_comp]
  apply read_kernel _ _ d
  intro S
  change η (φ.torsionCoeffToDualKerCoeff S) = 0 ↔ _
  rw [← map_zero η, bij.injective.eq_iff]
  exact geometric_kernel t φ d kill S

end
end CasselsRelations.Arith
