module

public import CasselsArithmetic.SelmerPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
  (φ : Isogeny V.toAffine (model a b).toAffine)
  (d : φ.degree = 2) (t : OnlyTwo (W := model a b) (torsionT a b))
  {η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
  (j : Function.Bijective η)

def marksFive (φ : Isogeny V.toAffine (model a b).toAffine)
    (η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = 5 ∧ value u ≠ 0 ∧
    explicitCoeff1 _ _ η continuous_of_discreteTopology (φ.kummerMap (torsionT a b)) = value u

include d t j in
theorem isogeny_five {k : ℚ} (f : b = 5*k^2) : marksFive φ η := by
  have m : (model a b).toAffine.Nonsingular 0 0 := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff];simp [model]
  have y : (model a b).toAffine.polynomialY.evalEval 0 0 = 0 := by
    rw [evalEval_polynomialY_zero];rfl
  have g := φ.degree_dual.trans d
  have r := isogeny_read (W := model a b) (V := V) m y φ.dual g (kills_mark φ.dual g t)
  let reads (ψ : Isogeny V.toAffine (model a b).toAffine) : Prop :=
    ∃ ξ : (ofIsogeny ψ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2,
      Function.Bijective ξ ∧ ∀ P, explicitCoeff1 _ _ ξ continuous_of_discreteTopology
        (ψ.kummerMap P) = value ((model a b).twoDescentUnit m y P)
  change reads φ.dual.dual at r
  rw [Isogeny.dual_dual] at r
  obtain ⟨ξ,i,h⟩ := r
  have eq : ξ = η := by
    ext1 x
    apply two_ext (natCard_kummerCoeff (two_unit ℚ))
    rw [← map_zero ξ,i.injective.eq_iff,map_zero ξ,← map_zero η,j.injective.eq_iff]
  have q : ((model a b).twoDescentUnit m y (.some 0 0 m) : ℚ) = 5*k^2 := by
    rw [coe_twoDescentUnit_some_of_eq _ _ _ _ rfl,evalEval_polynomialX_zero,neg_neg]
    exact f
  obtain ⟨u,p,z⟩ := value_factor q
  exact ⟨u,p,value_five_ne p,by rw [← eq];exact (h _).trans z⟩

end
end CasselsRelations.Arith
